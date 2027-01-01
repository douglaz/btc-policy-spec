"""Executable checks for the published key and descriptor/manifest fixtures.

This is not a general descriptor implementation. The normalization probe accepts
only the wpkh public-key expressions used by the published MAN-39 fixtures.
Cryptographic operations use the independent library flake.nix pins (cryptography).
"""

import base64
import hashlib
import hmac
import ipaddress
import json
from pathlib import Path
import re
import struct

from cryptography.exceptions import InvalidSignature
from cryptography.hazmat.primitives import hashes
from cryptography.hazmat.primitives.asymmetric import ec, utils
from cryptography.hazmat.primitives.serialization import Encoding, PublicFormat

ORDER = 0xFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFEBAAEDCE6AF48A03BBFD25E8CD0364141
REVISION = 5
INPUT_CHARSET = "0123456789()[],'/*abcdefgh@:$%{}IJKLMNOPQRSTUVWXYZ&+-.;<=>?!^_|~ijklmnopqrstuvwxyzABCDEFGH`#\"\\ "
CHECKSUM_CHARSET = "qpzry9x8gf2tvdw0s3jn54khce6mua7l"


def tagged_hash(tag, message):
    tag_hash = hashlib.sha256(tag.encode("ascii")).digest()
    return hashlib.sha256(tag_hash + tag_hash + message).digest()


def public_key(secret):
    scalar = int.from_bytes(secret, "big")
    if not 1 <= scalar < ORDER:
        raise ValueError("invalid secp256k1 scalar")
    return ec.derive_private_key(scalar, ec.SECP256K1()).public_key().public_bytes(
        Encoding.X962, PublicFormat.CompressedPoint
    ).hex()


CHAIN_CODE_TEXT = "btc-policy/guardian-chain-code/v0"
HARDENED = 2**31


def bip32_child(secret, chain, number):
    """BIP-32's private parent key to private child key; an invalid child is an error."""
    data = b"\0" + secret if number >= HARDENED else bytes.fromhex(public_key(secret))
    digest = hmac.digest(chain, data + struct.pack(">I", number), "sha512")
    tweak = int.from_bytes(digest[:32], "big")
    scalar = (tweak + int.from_bytes(secret, "big")) % ORDER
    if tweak >= ORDER or not scalar:
        raise ValueError("BIP-32 declares the child invalid")
    return scalar.to_bytes(32, "big"), digest[32:]


def guardian_chain_code():
    """MAN-16's constant, as its text and as the hex printed beside it."""
    owner = requirement_text("09-manifest-config-ceremony.md", "MAN-16")
    constant = hashlib.sha256(CHAIN_CODE_TEXT.encode("ascii")).hexdigest()
    if f'"{CHAIN_CODE_TEXT}"' not in owner or re.findall(r"= ([0-9a-f]{64})\b", owner) != [constant]:
        raise ValueError(f"MAN-16 does not publish the chain code {constant}")
    return bytes.fromhex(constant)


def signing_secret(parent):
    middle, chain = bip32_child(parent, guardian_chain_code(), 0)
    return bip32_child(middle, chain, 0)[0]


def channel_secret(secret):
    """NCH-4's channel key from the signing secret."""
    channel = tagged_hash("btc-policy/channel-key/v0", secret)
    for counter in range(256):
        if 1 <= int.from_bytes(channel, "big") < ORDER:
            break
        channel = tagged_hash("btc-policy/channel-key/v0", secret + bytes([counter]))
    return channel


def public_bundle(parent):
    """MAN-17's public bundle of the guardian that drew this parent secret."""
    secret = signing_secret(parent)
    return {"parent_pubkey": public_key(parent), "signing_pubkey": public_key(secret),
            "channel_pubkey": public_key(channel_secret(secret))}


def check_node_key(vector):
    """WIR-33: the drawn parent (MAN-16) to the signing key and NCH-4's channel key. WIR-13 is
    this guardian's bundle."""
    parent = bytes.fromhex(vector["parent_secret"])
    if len(parent) != 32:
        raise ValueError("node-key parent_secret is not 32 bytes (MAN-16)")
    secret = signing_secret(parent)
    channel = channel_secret(secret)
    expected = {
        "parent_secret": parent.hex(), "parent_pubkey": public_key(parent),
        "chain_code": guardian_chain_code().hex(),
        "signing_secret": secret.hex(), "signing_pubkey": public_key(secret),
        "channel_secret": channel.hex(), "channel_pubkey": public_key(channel),
    }
    if set(vector) != set(expected):
        raise ValueError(f"node-key fields differ: {sorted(set(vector) ^ set(expected))}")
    for field, actual in expected.items():
        if vector[field] != actual:
            raise ValueError(f"node-key {field}: computed {actual}, published {vector[field]}")
    bundle = json.loads(fenced("08-wire-contract.md", "WIR-13", "json"))
    if bundle != {k: expected[k] for k in ("parent_pubkey", "signing_pubkey", "channel_pubkey")}:
        raise ValueError("WIR-13's bundle is not the node-key vector's guardian")


BASE58 = "123456789ABCDEFGHJKLMNPQRSTUVWXYZabcdefghijkmnopqrstuvwxyz"
NETWORKS = {"bitcoin": ("0488b21e", "bc"), "signet": ("043587cf", "tb"), "regtest": ("043587cf", "bcrt")}


def fingerprint(pubkey):
    return hashlib.new("ripemd160", hashlib.sha256(bytes.fromhex(pubkey)).digest()).digest()[:4]


def extended(network, pubkey, chain, depth=0, parent=bytes(4), number=0):
    raw = (bytes.fromhex(NETWORKS[network][0]) + bytes([depth]) + parent + struct.pack(">I", number)
           + chain + bytes.fromhex(pubkey))
    raw += hashlib.sha256(hashlib.sha256(raw).digest()).digest()[:4]
    value, text = int.from_bytes(raw, "big"), ""
    while value:
        value, digit = divmod(value, 58)
        text = BASE58[digit] + text
    return text


def device_key(network, seed, path):
    """MAN-47's key of a device with this BIP-32 seed: its account with origin, the definite key
    and the value of OPR-94's derivation field."""
    digest = hmac.digest(b"Bitcoin seed", bytes.fromhex(seed), "sha512")
    secret, chain, master = digest[:32], digest[32:], fingerprint(public_key(digest[:32]))
    numbers = [int(step.rstrip("'")) + HARDENED * step.endswith("'") for step in path.split("/")]
    for number in numbers:
        parent = fingerprint(public_key(secret))
        secret, chain = bip32_child(secret, chain, number)
    account = extended(network, public_key(secret), chain, len(numbers), parent, numbers[-1])
    for number in (0, 0):
        secret, chain = bip32_child(secret, chain, number)
    field = master + b"".join(struct.pack("<I", number) for number in (*numbers, 0, 0))
    return {"xpub": f"[{master.hex()}/{path}]{account}", "pubkey": public_key(secret),
            "derivation": field.hex()}


def segwit_address(network, script):
    """The BIP-173 address of a version 0 witness script hash."""
    program = int.from_bytes(hashlib.sha256(script).digest(), "big") << 4
    data = [0] + [program >> (5 * (51 - i)) & 31 for i in range(52)]
    prefix = NETWORKS[network][1]
    state = 1
    for value in [ord(c) >> 5 for c in prefix] + [0] + [ord(c) & 31 for c in prefix] + data + [0] * 6:
        top = state >> 25
        state = (state & 0x1FFFFFF) << 5 ^ value
        for bit, term in enumerate((0x3B6A57B2, 0x26508E6D, 0x1EA119FA, 0x3D4233DD, 0x2A1462B3)):
            state ^= term * (top >> bit & 1)
    data += [(state ^ 1) >> (5 * (5 - i)) & 31 for i in range(6)]
    return prefix + "1" + "".join(CHECKSUM_CHARSET[value] for value in data)


def wallet_policy_vault(case):
    """Seal a case's public values from its seeds and parent secrets alone."""
    network, threshold, lock = case["network"], case["threshold"], case["recovery_timelock"]
    user, *recovery = [{"seed": key["seed"], "path": key["path"]}
                       | device_key(network, key["seed"], key["path"])
                       for key in (case["user"], *case["recovery"])]
    guardians = []
    for guardian in case["guardians"]:
        parent = bytes.fromhex(guardian["parent_secret"])
        guardians.append({"parent_secret": parent.hex(), "parent_pubkey": public_key(parent),
                          "signing_pubkey": public_key(signing_secret(parent))})
    nodes = sorted(guardians, key=lambda g: g["signing_pubkey"])
    items = [user["xpub"]]
    for node in nodes:
        key = node["parent_pubkey"]
        items.append(f"[{fingerprint(key).hex()}/0]{extended(network, key, guardian_chain_code())}")
    items += [key["xpub"] for key in recovery]

    def shape(keys):
        normal, cold = ",".join(keys[1:-3]), ",".join(keys[-3:])
        return (f"wsh(or_i(and_v(v:pk({keys[0]}),multi({threshold},{normal})),"
                f"and_v(v:older({lock}),multi(2,{cold}))))")

    policy = {"descriptor_template": shape([f"@{i}/**" for i in range(len(items))]), "keys": items}
    body = shape([key["pubkey"] for key in (user,)] + [n["signing_pubkey"] for n in nodes]
                 + [key["pubkey"] for key in recovery])
    descriptor = body + "#" + checksum(body)
    script, _, _ = vault_witness_script(descriptor)
    return {"network": network, "threshold": threshold, "recovery_timelock": lock, "user": user,
            "recovery": recovery, "guardians": guardians,
            "wallet_policy_json": json.dumps(policy, separators=(",", ":")),
            "vault_descriptor": descriptor,
            "wallet_id": hashlib.sha256(descriptor.encode("ascii")).hexdigest(),
            "witness_script": script.hex(), "address": segwit_address(network, script)}


def check_wallet_policy(cases):
    """WIR-44: whole vaults sealed with MAN-47's option."""
    shapes = [(len(case["guardians"]), case["threshold"], case["network"]) for case in cases]
    if shapes != [(3, 2, "bitcoin"), (5, 3, "signet")]:
        raise ValueError(f"wallet-policy vaults {shapes} are not WIR-44's two")
    for case in cases:
        computed = wallet_policy_vault(case)
        for field in computed.keys() | case.keys():
            if case.get(field) != computed.get(field):
                raise ValueError(f"wallet-policy {field}: computed {computed.get(field)}, "
                                 f"published {case.get(field)}")


def checksum(body):
    """BIP380 checksum over the descriptor body (not a script hash)."""
    symbols, groups = [], []
    for char in body:
        index = INPUT_CHARSET.index(char)
        symbols.append(index & 31)
        groups.append(index >> 5)
        if len(groups) == 3:
            symbols.append(groups[0] * 9 + groups[1] * 3 + groups[2])
            groups = []
    if groups:
        symbols.append(groups[0] if len(groups) == 1 else groups[0] * 3 + groups[1])
    state = 1
    generators = (0xF5DEE51989, 0xA9FDCA3312, 0x1BAB10E32D, 0x3706B1677A, 0x644D626FFD)
    for symbol in symbols + [0] * 8:
        top = state >> 35
        state = ((state & 0x7FFFFFFFF) << 5) ^ symbol
        for bit, generator in enumerate(generators):
            if (top >> bit) & 1:
                state ^= generator
    state ^= 1
    return "".join(CHECKSUM_CHARSET[(state >> (5 * (7 - i))) & 31] for i in range(8))


def fixture_descriptor(text):
    body, marker, supplied = text.partition("#")
    if marker and supplied != checksum(body):
        raise ValueError("invalid descriptor checksum")
    match = re.fullmatch(r"wpkh\((\[[^\]]+\])?([A-Za-z0-9]+)((?:/[^()]*)?)\)", body)
    if not match:
        raise ValueError("descriptor fixture outside the verifier's wpkh subset")
    origin, key, path = match.groups()

    def step(value):
        if value.startswith("<") and value.endswith(">"):
            return "<" + ";".join(step(v) for v in value[1:-1].split(";")) + ">"
        if value in ("*", "*h", "*'"):
            return "*" if value == "*" else "*h"
        parsed = re.fullmatch(r"([0-9]+)([h']?)", value)
        if not parsed or int(parsed[1]) >= 2**31:
            raise ValueError("invalid child index")
        return str(int(parsed[1])) + ("'" if parsed[2] else "")

    def path_text(value):
        return "".join("/" + step(v) for v in value.split("/")[1:])

    if origin:
        fingerprint, _, tail = origin[1:-1].partition("/")
        if not re.fullmatch(r"[0-9a-fA-F]{8}", fingerprint):
            raise ValueError("invalid fingerprint")
        origin = "[" + fingerprint.lower() + (path_text("/" + tail) if tail else "") + "]"
    if re.fullmatch(r"[0-9a-fA-F]{66}", key):
        ec.EllipticCurvePublicKey.from_encoded_point(ec.SECP256K1(), bytes.fromhex(key))
        key = key.lower()
    normalized = "wpkh(" + (origin or "") + key + path_text(path) + ")"
    return normalized + "#" + checksum(normalized)


def var(value):
    if isinstance(value, str):
        value = value.encode("utf-8")
    return struct.pack("<I", len(value)) + value


def strings(values):
    return struct.pack("<I", len(values)) + b"".join(var(v) for v in values)


def manifest_preimage(fields, hot, escape):
    raw = bytes.fromhex(fields["wallet_id"]) + struct.pack("<I", fields["protocol_version"])
    raw += bytes.fromhex(fields["coordinator_auth_pubkey"])
    for field in ("max_msg_bytes", "hot_max_per_tx", "hot_max_per_window", "hot_window_secs"):
        raw += struct.pack("<Q", fields[field])
    raw += strings(sorted(set(hot) - {escape})) + var(escape)
    raw += struct.pack("<IQBB", fields["max_derivation_index"], fields["escape_feerate_floor"],
                       fields["escape_coverage_pct"], fields["network"])
    raw += struct.pack("<I", fields["policy_version"])
    raw += struct.pack("<QQ", fields["refresh_min_interval_secs"], fields["refresh_max_feerate"])
    raw += struct.pack("<I", len(fields["nodes"]))
    for node in sorted(fields["nodes"], key=lambda n: n["node_id"]):
        raw += struct.pack("<H", node["node_id"])
        raw += bytes.fromhex(node["signing_pubkey"]) + bytes.fromhex(node["channel_pubkey"])
        raw += strings(node["endpoints"])
    return raw


MANIFEST_FIELDS = {
    "vault_descriptor", "wallet_id", "protocol_version", "coordinator_auth_pubkey", "max_msg_bytes",
    "hot_max_per_tx", "hot_max_per_window", "hot_window_secs", "max_derivation_index",
    "escape_feerate_floor", "escape_coverage_pct", "network", "policy_version",
    "refresh_min_interval_secs", "refresh_max_feerate", "nodes",
}


def check_descriptor_manifest(vector):
    if set(vector["manifest"]) != MANIFEST_FIELDS:
        raise ValueError(f"manifest fields differ from revision {REVISION}: "
                         f"{sorted(set(vector['manifest']) ^ MANIFEST_FIELDS)}")
    if vector["manifest"]["protocol_version"] != REVISION:
        raise ValueError(f"manifest vector is not revision {REVISION}")
    vault = vector["manifest"]["vault_descriptor"]
    body, marker, supplied = vault.partition("#")
    if not marker or supplied != checksum(body):
        raise ValueError("vault descriptor checksum does not reproduce")
    if hashlib.sha256(vault.encode("ascii")).hexdigest() != vector["manifest"]["wallet_id"]:
        raise ValueError("vault descriptor does not reproduce wallet_id")
    hot = []
    for group in vector["descriptors"]:
        for spelling in group["inputs"]:
            got = fixture_descriptor(spelling)
            if got != group["canonical"]:
                raise ValueError(f"canonical descriptor: computed {got}, published {group['canonical']}")
        hot.append(group["canonical"])
    escape = hot.pop()
    for allowlist in (hot + [escape] + hot, list(reversed(hot)) + [escape]):
        preimage = manifest_preimage(vector["manifest"], allowlist, escape)
        if preimage.hex() != vector["preimage"]:
            raise ValueError("normalized manifest preimage differs from published bytes")
        if tagged_hash("btc-policy/manifest/v0", preimage).hex() != vector["manifest_hash"]:
            raise ValueError("normalized manifest hash differs from published digest")


class Reader:
    def __init__(self, data):
        self.data, self.offset = data, 0

    def take(self, size):
        end = self.offset + size
        if end > len(self.data):
            raise ValueError("length prefix or fixed field exceeds preimage")
        value, self.offset = self.data[self.offset:end], end
        return value

    def number(self, size=4):
        return int.from_bytes(self.take(size), "little")

    def revision(self):
        value = self.number()
        if value != REVISION:
            raise ValueError(f"preimage carries revision {value}, the wire contract is {REVISION}")

    def variable(self):
        return self.take(self.number())

    def strings(self):
        for _ in range(self.number()):
            self.variable()

    def finish(self):
        if self.offset != len(self.data):
            raise ValueError("unconsumed preimage bytes")


def validate_preimage(tag, data):
    """Check each published tag's positional field framing, independently of its hash."""
    reader = Reader(data)
    if tag == "btc-policy/channel-key/v0":
        reader.take(32)
    elif tag == "btc-policy/coord-request/v0":
        reader.take(32)
        reader.revision()
        kind = reader.number(1)
        reader.variable()
        if kind == 1:
            reader.variable()
            reader.variable()
        elif kind != 2:
            raise ValueError("invalid coordinator request tag")
        reader.variable()
        reader.take(8 + 4)
    elif tag == "btc-policy/manifest/v0":
        reader.take(32)
        reader.revision()
        reader.take(33 + 8 * 4)
        reader.strings()
        reader.variable()
        reader.take(4 + 8 + 1 + 1 + 4 + 8 + 8)
        for _ in range(reader.number()):
            reader.take(2 + 33 + 33)
            reader.strings()
    elif tag == "btc-policy/channel-endorsement/v0":
        reader.take(32 + 32 + 2 + 33)
        reader.revision()
        reader.strings()
    elif tag == "btc-policy/channel-envelope/v0":
        reader.variable()
        reader.revision()
        reader.take(32 + 32 + 2 + 2)
        reader.variable()
        if len(reader.variable()) != 16:
            raise ValueError("envelope nonce must decode to 16 bytes")
        reader.take(8)
    elif tag in ("btc-policy/tls-channel-binding/v0", "btc-policy/tls-coordinator-binding/v0"):
        reader.take(32 + 32)
    elif tag == "btc-policy/user-sig-hash/v0":
        while reader.offset < len(data):
            reader.variable()
            reader.take(1)
    else:
        raise ValueError(f"no framing schema for vector tag {tag!r}")
    reader.finish()


def witness_weight_profile():
    """Read CHN-34's own numbers, refusing wording the builder below does not implement."""
    document = (Path(__file__).resolve().parent.parent / "02-onchain-contract.md").read_text()
    match = re.search(r"^\*\*CHN-34\*\*(.*?)(?=^\*\*CHN-\d+\*\*|\Z)", document, re.M | re.S)
    if not match:
        raise ValueError("CHN-34: missing maximum-finalized-vsize owner")
    text = " ".join(match.group(1).split())

    def published(expression):
        """The one line that defines a size, read to the end of its block: a term after the captured
        ones, on that line or the next, is refused."""
        name = expression.split(" = ")[0]
        lines = re.findall(rf"^{name} = .*\n.*$", match.group(1), re.M)
        return re.fullmatch(expression + " *\n```", lines[0]) if len(lines) == 1 else None

    formula = published(r"W_N = (\d+) × t \+ (\d+) × n \+ (\d+) +weight units")
    script = re.search(r"witness script is `(\d+) × n \+ (\d+)` bytes", text)
    item = re.search(r"each signature stack item costs (\d+) bytes, being a one-byte push prefix "
                     r"over a \*\*(\d+)\*\*-byte item that is at most (\d+) bytes of strict-DER", text)
    # The OUTER framing terms are read from the published expression too. Hardcoding them let a
    # mutation of CHN-34's own `+ 2` (marker/flag) pass the gate unnoticed (F51).
    outer = published(r"maximum_finalized_vsize = ⌊\(4 × B \+ (\d+) \+ input_count × W_N \+ (\d+)\) / 4⌋")
    lower = published(r"L = (\d+) × t \+ u \+ (\d+) × n \+ (\d+) +weight units")
    recovery = published(r"W_R = (\d+) × n \+ (\d+) +weight units")
    if not (formula and script and item and outer and lower and recovery):
        raise ValueError("CHN-34: cannot parse the published witness-size terms")
    for phrase in ("`weight = 4 × B`", "the `t + 4` elements of `CHN-9`",
                   "MUST NOT be substituted by name"):
        if phrase not in text:
            raise ValueError("CHN-34: unsupported framing or accessor semantics")
    return (tuple(int(g) for g in formula.groups()), tuple(int(g) for g in script.groups()),
            tuple(int(g) for g in item.groups()), tuple(int(g) for g in outer.groups()),
            tuple(int(g) for g in lower.groups()), tuple(int(g) for g in recovery.groups()))


def _synthetic_key(index):
    return ec.derive_private_key(index, ec.SECP256K1()).public_key().public_bytes(
        Encoding.X962, PublicFormat.CompressedPoint).hex()


def admitted_shapes():
    """CHN-2's admitted thresholds, read from its own 'up to t-of-n' sentence."""
    document = (Path(__file__).resolve().parent.parent / "02-onchain-contract.md").read_text()
    match = re.search(r"up to (\d+)-of-(\d+)", document)
    if not match or int(match.group(2)) != 2 * int(match.group(1)) - 1:
        raise ValueError("CHN-2: cannot read the maximum n = 2t - 1 shape")
    return set(range(2, int(match.group(1)) + 1))


def measure_shape(threshold, nodes, timelock=4224679):
    """Serialize a shape's script and witnesses and return the script's length, the maximum Normal
    witness, the smallest Normal witness for each length `u` of the user's item, and the maximum
    Recovery witness."""
    keys = [_synthetic_key(i) for i in range(2, 2 + nodes + 4)]
    descriptor = (f"wsh(or_i(and_v(v:pk({keys[0]}),multi({threshold},{','.join(keys[1:1 + nodes])}))"
                  f",and_v(v:older({timelock}),multi(2,{','.join(keys[1 + nodes:])}))))")
    script, parsed_t, parsed_n = vault_witness_script(descriptor)
    if (parsed_t, parsed_n) != (threshold, nodes):
        raise ValueError("synthetic shape did not round-trip through the template parser")
    signature = max_der_signature() + b"\x01"
    shortest = MIN_DER_SIGNATURE + b"\x01"

    def measure(stack):
        return len(compact_size(len(stack)) + b"".join(compact_size(len(e)) + e for e in stack))

    # A Normal witness ends in the user's signature, the selector and the script; a Recovery one
    # holds the dummy, two signatures, the empty selector and the script (CHN-9).
    smallest = {len(user): measure([b""] + [shortest] * threshold + [user, b"\x01", script])
                for user in (shortest, signature)}
    return (len(script), measure([b""] + [signature] * threshold + [signature, b"\x01", script]),
            smallest, measure([b"", signature, signature, b"", script]))


# The shortest strict-DER encoding of two positive integers: r = s = 1.
MIN_DER_SIGNATURE = bytes.fromhex("3006020101020101")


def max_der_signature():
    """A maximum-length low-S strict-DER signature: r may need a leading zero, s never does."""
    return (b"\x30" + bytes([4 + 33 + 32]) + b"\x02\x21" + b"\x00" + (ORDER - 1).to_bytes(32, "big")
            + b"\x02\x20" + (ORDER // 2).to_bytes(32, "big"))


def compact_size(value):
    if value < 253:
        return bytes([value])
    if value <= 0xFFFF:
        return b"\xfd" + struct.pack("<H", value)
    raise ValueError("fixture CompactSize beyond the published range")


def _push(payload):
    if len(payload) >= 76:
        raise ValueError("fixture push beyond a single-byte opcode")
    return bytes([len(payload)]) + payload


def canonical_lock(value):
    """CHN-4: the BIP68 time flag, a non-zero 16-bit unit count, and no other bit."""
    return value >> 16 == 0x40 and value & 0xFFFF != 0


def check_recovery_locks(vector):
    """Parse CHN-1's template under each published lock; a refusal must be CHN-4's."""
    if not vector["accepted"] or not vector["refused"]:
        raise ValueError("recovery-lock vector needs accepted and refused cases")
    template = vector["template"]
    if template.count("{lock}") != 1:
        raise ValueError("recovery-lock template carries no single lock position")
    for lock in vector["accepted"]:
        vault_witness_script(template.replace("{lock}", str(lock)))
    for lock in vector["refused"]:
        try:
            vault_witness_script(template.replace("{lock}", str(lock)))
        except ValueError as error:
            if "CHN-4" not in str(error):
                raise
        else:
            raise ValueError(f"CHN-4 refuses lock {lock}, the template parser accepts it")


def vault_witness_script(descriptor):
    """Serialize CHN-1's template from its own keys; never a length formula."""
    body = descriptor.split("#")[0]
    shape = re.fullmatch(
        r"wsh\(or_i\(and_v\(v:pk\((0[23][0-9a-f]{64})\),multi\((\d+),((?:0[23][0-9a-f]{64},?)+)\)\),"
        r"and_v\(v:older\((\d+)\),multi\(2,((?:0[23][0-9a-f]{64},?){3})\)\)\)\)", body)
    if not shape:
        raise ValueError("witness-weight descriptor is not the CHN-1 template")
    user, threshold, nodes, timelock, recovery = shape.groups()
    nodes, recovery = nodes.split(","), recovery.split(",")
    threshold = int(threshold)
    if not canonical_lock(int(timelock)):
        raise ValueError("CHN-4 timelock is not `0x00400000 | units` with 1 <= units <= 65535")
    if len(set([user] + nodes + recovery)) != 1 + len(nodes) + 3:
        raise ValueError("CHN-5 requires globally distinct keys")
    raw = b"\x63" + _push(bytes.fromhex(user)) + b"\xad"
    raw += bytes([0x50 + threshold]) + b"".join(_push(bytes.fromhex(k)) for k in nodes)
    raw += bytes([0x50 + len(nodes)]) + b"\xae"
    raw += b"\x67" + _push(int(timelock).to_bytes(3, "little")) + b"\xb2\x69"
    raw += b"\x52" + b"".join(_push(bytes.fromhex(k)) for k in recovery) + b"\x53\xae"
    return raw + b"\x68", threshold, len(nodes)


def check_witness_weight(vector):
    ((w_t, w_n, w_c), (s_n, s_c), (item_bytes, sig_bytes, der_bytes),
     (outer_framing, outer_round), (l_t, l_n, l_c), (r_n, r_c)) = witness_weight_profile()
    script, threshold, nodes = vault_witness_script(vector["vault_descriptor"])
    if (threshold, nodes) != (vector["t"], vector["n"]):
        raise ValueError("witness-weight shape differs from the descriptor's")
    if script.hex() != vector["witness_script"] or len(script) != vector["witness_script_bytes"]:
        raise ValueError("serialized witness script differs from the published bytes")
    if len(script) != s_n * nodes + s_c:
        raise ValueError(f"witness script measures {len(script)}, CHN-34 says {s_n * nodes + s_c}")

    der = max_der_signature()
    if len(der) != der_bytes or len(der) + 1 != sig_bytes:
        raise ValueError(f"maximum DER measures {len(der)}, CHN-34 says {der_bytes}")
    signature = der + b"\x01"
    stack = [b""] + [signature] * threshold + [signature, b"\x01", script]
    if len(stack) != vector["witness_items"] or len(stack) != threshold + 4:
        raise ValueError("witness stack is not CHN-9's t + 4 elements")
    witness = compact_size(len(stack)) + b"".join(compact_size(len(e)) + e for e in stack)
    if len(compact_size(len(signature)) + signature) != item_bytes:
        raise ValueError("signature stack item differs from CHN-34's per-item cost")
    published = vector["max_witness_weight_per_input"]
    if len(witness) != published:
        raise ValueError(f"serialized witness measures {len(witness)} WU, published {published}")
    if len(witness) != w_t * threshold + w_n * nodes + w_c:
        raise ValueError("measured witness disagrees with CHN-34's W_N")

    worked = vector["worked_transaction"]
    raw = bytes.fromhex(worked["unsigned_serialization"])
    if len(raw) != worked["base_bytes"]:
        raise ValueError("worked transaction length differs from its published legacy size")
    if raw[4] != worked["input_count"]:
        raise ValueError("worked transaction input count differs")
    weight = 4 * len(raw) + outer_framing + worked["input_count"] * len(witness)
    if weight != worked["maximum_weight"]:
        raise ValueError(f"worked transaction weight measures {weight}, published "
                         f"{worked['maximum_weight']}")
    if (weight + outer_round) // 4 != worked["maximum_finalized_vsize"]:
        raise ValueError("worked transaction vsize differs from CHN-34")

    # Every shape is MEASURED by serializing a synthetic vault of that shape. Checking the rows
    # against the formula instead would agree with a framing error rather than catch it (F51).
    # The table must cover exactly CHN-2's shapes: a dropped row passed unnoticed (F56).
    thresholds = [row["t"] for row in vector["shape_table"]]
    if sorted(thresholds) != sorted(admitted_shapes()) or len(set(thresholds)) != len(thresholds):
        raise ValueError(f"shape table covers t={sorted(thresholds)}, CHN-2 admits "
                         f"t={sorted(admitted_shapes())}")
    for row in vector["shape_table"]:
        if row["n"] != 2 * row["t"] - 1:
            raise ValueError("shape table row is not CHN-2's n = 2t - 1")
        measured = measure_shape(row["t"], row["n"])
        measured_script, measured_witness, smallest, recovery = measured
        # CHN-34 claims the script length is invariant across every sealed CHN-4 lock; measure
        # both ends of the field rather than trust the claim (F56).
        for timelock in ((1 << 22) | 1, 0x40FFFF):
            other = measure_shape(row["t"], row["n"], timelock)
            if other != measured:
                raise ValueError(f"shape t={row['t']}: lock {timelock:#x} measures {other}, "
                                 f"default {measured}; CHN-34's invariance claim fails")
        if measured_script != row["witness_script_bytes"]:
            raise ValueError(f"shape t={row['t']}: script measures {measured_script}, published "
                             f"{row['witness_script_bytes']}")
        if measured_witness != row["max_witness_weight_per_input"]:
            raise ValueError(f"shape t={row['t']}: witness measures {measured_witness}, published "
                             f"{row['max_witness_weight_per_input']}")
        if (measured_script != s_n * row["n"] + s_c
                or measured_witness != w_t * row["t"] + w_n * row["n"] + w_c):
            raise ValueError(f"shape table row t={row['t']} differs from CHN-34's formula")
        for user, witness in smallest.items():
            if witness != l_t * row["t"] + user + l_n * row["n"] + l_c:
                raise ValueError(f"shape t={row['t']}: the smallest witness with a {user}-byte user "
                                 f"item measures {witness}, which is not CHN-34's L")
        if recovery != r_n * row["n"] + r_c:
            raise ValueError(f"shape t={row['t']}: the Recovery witness measures {recovery}, which "
                             "is not CHN-34's W_R")


def requirement_text(document, identifier):
    prefix = identifier.split("-")[0]
    text = (Path(__file__).resolve().parent.parent / document).read_bytes().decode("utf-8")
    match = re.search(rf"^\*\*{identifier}\*\*(.*?)(?=^\*\*{prefix}-\d+\*\*|\Z)", text, re.M | re.S)
    if not match:
        raise ValueError(f"{identifier}: missing owner in {document}")
    return match[1]


def requirement(document, identifier):
    return " ".join(requirement_text(document, identifier).split())


def fenced(document, identifier, language):
    blocks = re.findall(rf"^```{language}\n(.*?)^```", requirement_text(document, identifier), re.M | re.S)
    if len(blocks) != 1:
        raise ValueError(f"{identifier}: {len(blocks)} {language} blocks, expected one")
    return blocks[0]


NETWORK_CODES = {"bitcoin": 1, "signet": 2, "regtest": 3}


def canonical_configuration(spec, bundles):
    """Render WIR-15's text from WIR-14's input, whose descriptors are normalized, and WIR-47's bundles."""
    def text(value):
        if isinstance(value, list):
            return "[" + ", ".join(map(text, value)) + "]"
        if isinstance(value, bool):
            return "true" if value else "false"
        return f'"{value}"' if isinstance(value, str) else str(value)

    def table(header, pairs):
        return (f"\n{header}\n" if header else "") + "".join(f"{k} = {text(v)}\n" for k, v in pairs)

    policy, codes = spec["policy"], [pairing_code(line) for line in spec["guardians"]]
    if len(codes) != len(bundles):
        raise ValueError("WIR-14 and WIR-47 name different numbers of guardians")
    guardians = sorted(({**bundle, "endpoints": code["endpoints"]} for code, bundle in zip(codes, bundles)),
                       key=lambda g: g["signing_pubkey"])
    nodes = [{"node_id": i, **{k: g[k] for k in ("signing_pubkey", "channel_pubkey")},
              "channel_endorsement": "", "endpoints": g["endpoints"]} for i, g in enumerate(guardians)]
    keys = ",".join(node["signing_pubkey"] for node in nodes)
    body = (f"wsh(or_i(and_v(v:pk({spec['user_pubkey']}),multi({(len(nodes) + 1) // 2},{keys})),"
            f"and_v(v:older({spec['recovery_timelock']}),multi(2,{','.join(spec['recovery_pubkeys'])}))))")
    vault, escape = (d + "#" + checksum(d) for d in (body, spec["escape_descriptor"]))
    hot = sorted({d + "#" + checksum(d) for d in spec["hot_allowlist"]} - {escape})
    manifest_hash = tagged_hash("btc-policy/manifest/v0", manifest_preimage(
        {**policy, "wallet_id": hashlib.sha256(vault.encode()).hexdigest(), "protocol_version": REVISION,
         "coordinator_auth_pubkey": spec["coordinator_auth_pubkey"],
         "network": NETWORK_CODES[spec["network"]], "nodes": nodes}, hot, escape)).hex()
    local = ("combine_slack_secs", "duress_delay_secs", "epsilon_secs", "delivery_horizon_secs")
    top = [("protocol_version", REVISION), ("network", spec["network"]),
           ("policy_version", policy["policy_version"]), ("descriptor", vault),
           ("escape_descriptor", escape), ("allowlist", hot + [escape]),
           ("coordinator_auth_pubkey", spec["coordinator_auth_pubkey"])]
    top += [(k, policy[k]) for k in (
        "max_derivation_index", "hot_max_per_tx", "hot_max_per_window", "hot_window_secs",
        "refresh_min_interval_secs", "refresh_max_feerate", "escape_coverage_pct",
        "escape_feerate_floor", "hold_secs", "max_commitment_age_secs")]
    top += [(k, policy[k]) for k in local if k in policy]
    top += [("read_auth", True)] if spec.get("read_auth") else []
    budget = spec["pin_attempt_budget"]
    out = "# btc-policy vault configuration. It holds no secret.\n" + table("", top)
    out += table("[pin_attempt_budget]", [(k, budget[k]) for k in (
        "max_attempts", "window_secs", "backoff_schedule", "lockout_secs")])
    if "escape_operator" in spec:
        link = spec["escape_operator"]
        out += table("[escape_operator]", [(k, link[k]) for k in ("recipient", "endpoint", "tls_pubkey_hex")
                                           if k in link])
    out += table("[channel]", [("expected_manifest_hash", manifest_hash),
                               ("max_msg_bytes", policy["max_msg_bytes"])])
    return out + "".join(table("[[channel.nodes]]", node.items()) for node in nodes)


def check_canonical_configuration(vector):
    """WIR-15's block is, byte for byte, the configuration of WIR-14's input and WIR-47's bundles."""
    spec = json.loads(fenced("08-wire-contract.md", "WIR-14", "json"))
    computed = canonical_configuration(spec, vector["bundles"]).splitlines(keepends=True)
    published = fenced("08-wire-contract.md", "WIR-15", "toml").splitlines(keepends=True)
    for number, (got, shown) in enumerate(zip(computed, published), 1):
        if got != shown:
            raise ValueError(f"WIR-15 configuration line {number}: computed {got!r}, published {shown!r}")
    if len(computed) != len(published):
        raise ValueError(f"WIR-15 configuration: computed {len(computed)} lines, published {len(published)}")
    return "".join(computed)


def admitted_endpoint(text):
    """One endpoint of MAN-4's two forms: an address in its one spelling, or a host name."""
    match = re.fullmatch(r"(\[[^\]/,]+\]|[^:\[\]/,]+):([1-9][0-9]{0,4})", text)
    if not match or int(match[2]) > 65535:
        return False
    host = match[1]
    if host[0] == "[" or re.fullmatch(r"[0-9.]+", host):
        try:
            address = ipaddress.ip_address(host.strip("[]"))
        except ValueError:
            return False
        spelled = f"[{address}]" if address.version == 6 else str(address)
        return spelled == host and not address.is_unspecified and (not address.is_loopback or host == "127.0.0.1")
    return re.fullmatch(r"[A-Za-z0-9]([A-Za-z0-9-]*[A-Za-z0-9])?(\.[A-Za-z0-9]([A-Za-z0-9-]*[A-Za-z0-9])?)*", host) is not None


def pairing_code(line):
    """Read one pairing code of WIR-45, whose checksum covers all that precedes it."""
    parts = line.strip().split("/")
    if len(parts) != 5:
        raise ValueError("pairing code: not WIR-45's five parts")
    if parts[0] != "btcpolicy1":
        raise ValueError("pairing code: another version")
    body, mark = line.strip().rsplit("/", 1)
    if hashlib.sha256(body.encode()).hexdigest()[:8] != mark:
        raise ValueError("pairing code: the checksum is not WIR-45's")
    endpoints = parts[1].split(",")
    loopback = [endpoint.startswith("127.") for endpoint in endpoints]
    if not all(map(admitted_endpoint, endpoints)) or any(loopback) and len(endpoints) > 1:
        raise ValueError("pairing code: an endpoint outside MAN-4's forms")
    if not re.fullmatch("[0-9a-f]{64}", parts[2]) or not re.fullmatch("[0-9a-f]{32}", parts[3]):
        raise ValueError("pairing code: the key or the secret is not lowercase hex of its length")
    return {"endpoints": endpoints, "tls_key": parts[2], "secret": parts[3]}


REFUSED_CODES = {
    "wrong-checksum": "the checksum", "missing-part": "five parts", "another-version": "another version",
    "endpoint-without-port": "an endpoint", "port-zero": "an endpoint", "malformed-address": "an endpoint",
    "unspecified-address": "an endpoint", "mixed-forms": "an endpoint",
    "upper-case-hex": "lowercase hex",
    "short-secret": "lowercase hex", "second-line": "five parts"}
# What each certificate was made with: the key, the tag and the guardian's TLS key.
SETUP_BINDINGS = {"bound": ("coordinator", "setup", "guardian_tls_key"),
                  "another-guardian": ("coordinator", "setup", "other_guardian_tls_key"),
                  "coordinator-tag": ("coordinator", "coordinator", "guardian_tls_key"),
                  "channel-tag": ("coordinator", "channel", "guardian_tls_key"),
                  "another-key": ("other_key", "setup", "guardian_tls_key")}
SETUP_BINDING_TAG, SETUP_CHECK_TAG = "btc-policy/tls-setup-binding/v0", "btc-policy/setup-check/v0"
SETUP_ATTEMPT_TAG = "btc-policy/setup-attempt/v0"


def check_setup(vector):
    """WIR-47: the bundles, the configuration's digest and code, the pairing codes and the bindings."""
    if (vector["binding_tag"], vector["check_tag"]) != (SETUP_BINDING_TAG, SETUP_CHECK_TAG):
        raise ValueError("setup: tags differ from WIR-20's")
    if [public_bundle(bytes.fromhex(parent)) for parent in vector["parent_secrets"]] != vector["bundles"]:
        raise ValueError("setup: the bundles are not those of the parent secrets")
    if tagged_hash(SETUP_ATTEMPT_TAG, bytes.fromhex(vector["attempt"])).hex() != vector["setup_attempt"]:
        raise ValueError("setup: the hash of the attempt is not API-19's")
    for name in ("07-node-api.md", "08-wire-contract.md"):
        if set(re.findall(r'"setup_attempt": "([0-9a-f]*)"', (Path(__file__).resolve().parent.parent / name).read_text())) != {vector["setup_attempt"]}:
            raise ValueError(f"{name}: a /healthz example does not carry the vector's setup_attempt")
    digest = tagged_hash(SETUP_CHECK_TAG, check_canonical_configuration(vector).encode())
    short = base64.b32encode(digest[:10]).decode()
    shown = "-".join(short[i:i + 4] for i in range(0, 16, 4))
    if (digest.hex(), shown) != (vector["check_digest"], vector["check_code"]):
        raise ValueError(f"setup: computed check {digest.hex()} {shown} differs from the vector")
    for case in vector["codes"]["accepted"]:
        if pairing_code(case["code"]) != {k: case[k] for k in ("endpoints", "tls_key", "secret")}:
            raise ValueError("setup: a pairing code does not read as published")
    refused = {case["name"]: case["code"] for case in vector["codes"]["refused"]}
    if set(refused) != set(REFUSED_CODES):
        raise ValueError("setup: the refused codes are not WIR-47's")
    for name, code in refused.items():
        body, mark = code.rsplit("/", 1)
        if (hashlib.sha256(body.encode()).hexdigest()[:8] == mark) != (name != "wrong-checksum"):
            raise ValueError(f"setup: the checksum of the code {name} is not as its name says")
        try:
            pairing_code(code)
        except ValueError as error:
            if REFUSED_CODES[name] in str(error):
                continue
            raise ValueError(f"setup: the code {name} is refused for another fault, {error}") from error
        raise ValueError(f"setup: WIR-45 admits the code published as refused, {name}")
    binding = vector["binding"]
    if [case["name"] for case in binding["cases"]] != list(SETUP_BINDINGS):
        raise ValueError("setup: the bindings are not WIR-47's")
    if len({binding[k] for k in ("coordinator", "other_key", "guardian_tls_key", "other_guardian_tls_key")}) != 4:
        raise ValueError("setup: the keys of the bindings are not four")
    tags = {"setup": SETUP_BINDING_TAG, "channel": BINDING_TAGS[0], "coordinator": BINDING_TAGS[1]}

    def verifies(certificate, key, tag, target):
        profile = {"manifest_hash": binding[target], "members": [], "channel_tag": "",
                   "coordinator": binding[key], "coordinator_tag": tags[tag]}
        return binding_class(profile, bytes.fromhex(certificate)) == "coordinator"

    for case in binding["cases"]:
        name, certificate = case["name"], case["certificate"]
        bound = verifies(certificate, *SETUP_BINDINGS["bound"])
        if bound != case["bound"] or bound != (name == "bound"):
            raise ValueError(f"setup binding {name}: computed {bound}, vector says {case['bound']}")
        if not verifies(certificate, *SETUP_BINDINGS[name]):
            raise ValueError(f"setup binding {name}: its proof is not the one its name says")


def wire_profile():
    """Read NCH-43's own sizes, refusing wording the serializer below does not implement."""
    text = requirement("06-node-channel.md", "NCH-43")
    number = r"([\d][\d \u202f,]*\d|\d+)"

    def figure(pattern, name):
        match = re.search(pattern.replace("NUM", number), text)
        if not match:
            raise ValueError(f"NCH-43: cannot read {name}")
        return int(re.sub(r"\D", "", match[1]))

    return {
        "spend_pad": figure(r"`P = S \+ NUM`", "the Spend pad"),
        "refresh_pad": figure(r"`P = S \+ \d+`.*?`P = S \+ NUM`", "the Refresh pad"),
        "partial": figure(r"Partial payload is NUM bytes", "the Partial payload"),
        "envelope": figure(r"padded to NUM bytes", "the envelope's non-payload part"),
        "partial_wire": figure(r"Partial envelope NUM bytes", "the Partial envelope"),
        "default_bytes": figure(r"default `B = NUM`", "the default message bound"),
        "max_payload": figure(r"admits NUM\b", "the largest padded payload"),
    }


def canonical_json(value):
    """Compact JSON in field order: raw UTF-8, `\\u00xx` for every control character (WIR-12)."""
    text = json.dumps(value, separators=(",", ":"), ensure_ascii=False)
    for short, code in (("\\b", 8), ("\\t", 9), ("\\n", 10), ("\\f", 12), ("\\r", 13)):
        text = re.sub(r"(?<!\\)((?:\\\\)*)" + re.escape(short), rf"\g<1>\\u{code:04x}", text)
    return text.encode("utf-8")


def verify_low_s(pubkey, digest, signature):
    der = bytes.fromhex(signature)
    r, s = utils.decode_dss_signature(der)
    if s > ORDER // 2 or utils.encode_dss_signature(r, s) != der:
        raise ValueError("signature is not low-S strict DER")
    point = ec.EllipticCurvePublicKey.from_encoded_point(ec.SECP256K1(), bytes.fromhex(pubkey))
    try:
        point.verify(der, digest, ec.ECDSA(utils.Prehashed(hashes.SHA256())))
    except InvalidSignature as error:
        raise ValueError("signature does not verify over the recomputed digest") from error


def request_preimage(wallet_id, kind, fields):
    raw = bytes.fromhex(wallet_id) + struct.pack("<I", REVISION)
    if kind == "spend":
        raw += b"\x01" + var(fields["spend"]) + var(fields["escape"]) + var(fields["pin"])
    else:
        raw += b"\x02" + var(fields["refresh"])
    return raw + var(fields["nonce"]) + struct.pack("<QI", fields["expiry"], fields["policy_version"])


REQUEST_ORDER = {
    "spend": ["spend", "escape", "pin", "nonce", "expiry", "policy_version", "coord_sig"],
    "refresh": ["refresh", "nonce", "expiry", "policy_version", "coord_sig"],
}
PARTIAL_ORDER = ["commitment_id", "wallet_id", "txid", "input", "signer_node_id", "sighash_type",
                 "spend_purpose", "user_sig_hash", "partial_sig"]


def check_wire(vector):
    """Serialize, authenticate, pad and size one message of each class from its fields."""
    sizes = wire_profile()
    capacity = 3 * ((sizes["default_bytes"] - sizes["envelope"]) // 4)
    if capacity != sizes["max_payload"]:
        raise ValueError(f"NCH-43: default bound admits {capacity}, published {sizes['max_payload']}")
    if sizes["envelope"] + 4 * -(-sizes["partial"] // 3) != sizes["partial_wire"]:
        raise ValueError("NCH-43: Partial envelope differs from its own formula")
    payloads = {}
    if [case["kind"] for case in vector["requests"]] != ["spend", "refresh"]:
        raise ValueError("wire vector must publish one Spend and one Refresh")
    for case in vector["requests"]:
        kind, fields = case["kind"], case["fields"]
        if list(fields) != REQUEST_ORDER[kind]:
            raise ValueError(f"{kind}: fields are not in the canonical order")
        preimage = request_preimage(vector["wallet_id"], kind, fields)
        validate_preimage("btc-policy/coord-request/v0", preimage)
        digest = tagged_hash("btc-policy/coord-request/v0", preimage)
        if digest.hex() != case["digest"]:
            raise ValueError(f"{kind}: computed request digest {digest.hex()}, published {case['digest']}")
        verify_low_s(vector["coordinator_auth_pubkey"], digest, fields["coord_sig"])
        raw = canonical_json({kind: fields})
        if raw.decode("utf-8") != case["canonical"]:
            raise ValueError(f"{kind}: canonical JSON differs from the published text")
        blank = {k: "" if k in ("pin", "nonce", "coord_sig") else v for k, v in fields.items()}
        shape = len(canonical_json({kind: blank}))
        padded = shape + sizes[kind + "_pad"]
        if len(raw) > padded:
            raise ValueError(f"{kind}: canonical JSON exceeds its padded size")
        emitted = sizes["envelope"] + 4 * -(-padded // 3)
        if (shape, padded, emitted) != (case["unpadded_bytes"], case["padded_bytes"], case["emitted_bytes"]):
            raise ValueError(f"{kind}: computed sizes {(shape, padded, emitted)} differ from the published")
        payloads[kind] = raw.ljust(padded, b" ")
    partial = vector["partial"]
    if list(partial) != PARTIAL_ORDER:
        raise ValueError("partial: fields are not in NCH-23's order")
    payloads["partial"] = canonical_json(partial).ljust(sizes["partial"], b" ")
    if len(payloads["partial"]) != sizes["partial"]:
        raise ValueError("partial: canonical JSON exceeds its padded size")
    envelope = vector["envelope"]
    if [case["payload"] for case in envelope["cases"]] != ["spend", "refresh", "partial"]:
        raise ValueError("wire vector must publish one envelope per payload class")
    for case in envelope["cases"]:
        payload = base64.b64encode(payloads[case["payload"]]).decode("ascii")
        kind = "partial" if case["payload"] == "partial" else "request"
        outer = {"msg_type": kind, "protocol_version": REVISION, "wallet_id": vector["wallet_id"],
                 "manifest_hash": envelope["manifest_hash"], "sender_node_id": envelope["sender_node_id"],
                 "recipient_node_id": envelope["recipient_node_id"], "payload_b64": payload,
                 "nonce": envelope["nonce"], "timestamp": envelope["timestamp"],
                 "channel_sig": case["channel_sig"]}
        preimage = (var(kind) + struct.pack("<I", REVISION)
                    + bytes.fromhex(outer["wallet_id"] + outer["manifest_hash"])
                    + struct.pack("<HH", outer["sender_node_id"], outer["recipient_node_id"])
                    + var(payload) + var(bytes.fromhex(outer["nonce"])) + struct.pack("<Q", outer["timestamp"]))
        validate_preimage("btc-policy/channel-envelope/v0", preimage)
        verify_low_s(envelope["channel_pubkey"], tagged_hash("btc-policy/channel-envelope/v0", preimage),
                     case["channel_sig"])
        raw = canonical_json(outer)
        width = sizes["envelope"] + len(payload)
        if len(raw) > width:
            raise ValueError(f"{case['payload']}: envelope exceeds NCH-43's non-payload bound")
        wire = raw.ljust(width, b" ")
        if (len(wire), hashlib.sha256(wire).hexdigest()) != (case["wire_bytes"], case["wire_sha256"]):
            raise ValueError(f"{case['payload']}: emitted envelope is {len(wire)} bytes with sha256 "
                             f"{hashlib.sha256(wire).hexdigest()}, published otherwise")


def check_commitment(vector):
    f = vector["fields"]
    raw = bytes.fromhex(f["wallet_id"]) + struct.pack(">iII", f["version"], f["lock_time"], len(f["inputs"]))
    for entry in f["inputs"]:
        raw += bytes.fromhex(entry["txid"])[::-1] + struct.pack(">II", entry["vout"], entry["sequence"])
    raw += struct.pack(">I", len(f["outputs"]))
    for output in f["outputs"]:
        script = bytes.fromhex(output["script"])
        raw += struct.pack(">I", len(script)) + script + struct.pack(">Q", output["amount"])
    raw += struct.pack(">QQI", f["fee"], f["expiry"], f["policy_version"])
    if raw.hex() != vector["preimage"]:
        raise ValueError("commitment fields do not reproduce the published preimage")
    if hashlib.sha256(raw).hexdigest() != vector["commitment_id"]:
        raise ValueError("single-SHA256 commitment id differs from the published digest")


BINDING_TAGS = ("btc-policy/tls-channel-binding/v0", "btc-policy/tls-coordinator-binding/v0")
BINDING_OID = "2.25.270205548249704595419336065827323936178"


def binding_class(vector, certificate):
    """WIR-39's classification, read with an X.509 library the node does not use."""
    from cryptography import x509
    from cryptography.hazmat.primitives.asymmetric import ed25519
    from cryptography.hazmat.primitives.serialization import Encoding as Enc, PublicFormat as Fmt
    try:
        cert = x509.load_der_x509_certificate(certificate)
        if cert.public_bytes(Enc.DER) != certificate:
            return "refused"
        key = cert.public_key()
    except ValueError:
        return "refused"
    if not isinstance(key, ed25519.Ed25519PublicKey):
        return "refused"
    extensions = list(cert.extensions)
    if (len(certificate) != 324 or cert.version != x509.Version.v3 or len(extensions) != 1
            or extensions[0].oid.dotted_string != BINDING_OID or extensions[0].critical):
        return "unbound"
    proof = extensions[0].value.value
    if len(proof) != 64:
        return "unbound"
    r, s = int.from_bytes(proof[:32], "big"), int.from_bytes(proof[32:], "big")
    if not (0 < r < ORDER and 0 < s <= ORDER // 2):
        return "unbound"
    der = utils.encode_dss_signature(r, s)
    tls_key = key.public_bytes(Enc.Raw, Fmt.Raw)
    manifest_hash = bytes.fromhex(vector["manifest_hash"])

    def verifies(pubkey, tag):
        point = ec.EllipticCurvePublicKey.from_encoded_point(ec.SECP256K1(), bytes.fromhex(pubkey))
        digest = tagged_hash(tag, manifest_hash + tls_key)
        try:
            point.verify(der, digest, ec.ECDSA(utils.Prehashed(hashes.SHA256())))
            return True
        except InvalidSignature:
            return False

    for index, pubkey in enumerate(vector["members"]):
        if verifies(pubkey, vector["channel_tag"]):
            return f"member-{index}"
    if verifies(vector["coordinator"], vector["coordinator_tag"]):
        return "coordinator"
    return "unbound"


def check_tls_binding(vector):
    """Every published certificate takes the class WIR-39 gives it."""
    if (vector["channel_tag"], vector["coordinator_tag"]) != BINDING_TAGS:
        raise ValueError("tls_binding: tags differ from WIR-20's")
    if vector["oid"] != BINDING_OID:
        raise ValueError("tls_binding: OID differs from WIR-39's")
    seen = set()
    for case in vector["cases"]:
        got = binding_class(vector, bytes.fromhex(case["certificate"]))
        if got != case["class"]:
            raise ValueError(f"tls_binding {case['name']}: computed class {got}, vector says {case['class']}")
        seen.add(got)
    wanted = {"refused", "unbound", "coordinator", "member-0"}
    if not wanted <= seen:
        raise ValueError(f"tls_binding: classes {sorted(wanted - seen)} have no case")


def check_escape_operator(vector):
    """WIR-41's three proofs reproduce from the published values."""
    import hmac
    credential = bytes.fromhex(vector["credential"])
    if len(credential) != 32:
        raise ValueError("escape_operator: the credential is not 32 bytes")
    for name in ("wallet_id", "txid", "challenge", "answer"):
        if not re.fullmatch(r"[0-9a-f]{64}", vector[name]):
            raise ValueError(f"escape_operator: {name} is not 64 lowercase hex characters")
    if not 0 <= vector["recipient"] < 2 ** 32:
        raise ValueError("escape_operator: recipient out of range")
    if sorted(vector["proofs"]) != ["listener", "node", "receipt"]:
        raise ValueError("escape_operator: the roles differ from WIR-41's")
    for role, proof in vector["proofs"].items():
        message = "\n".join(["btc-policy-node escape operator v1", role, vector["wallet_id"],
                             str(vector["recipient"]), vector["txid"], vector["challenge"],
                             vector["answer"]]).encode()
        if hmac.new(credential, message, hashlib.sha512).hexdigest() != proof:
            raise ValueError(f"escape_operator: computed {role} proof differs from the vector")
