# Protocol v1 (schema revision 4), frozen

Protocol v1 is the specification set at numeric schema revision `4` and the Lean formal layer that
carried it. It is preserved whole in this repository's history at commit
`4863fec4167b3da1900f13be598b2d911a2c7df2`. Landing Protocol v2 tags that commit `v1-protocol-rev4`.
`ADR-0030` records what Protocol v2 changed and why.

Nothing here is normative. A vault sealed at revision `4` follows the frozen set, not the documents
at the repository root: `MAN-3` fixes the revision a manifest carries, and there is no upgrade in
place (`ADR-0005`).

## What the commit holds

- The root documents as they stood at revision `4`, the escape fee ladder and the claw-back included.
- The formal layer in `tools/formal/`: 84,460 lines of Lean in 113 files under the `BtcPolicy`
  namespace, with the gates and planted controls that checked it.
- The revision `4` byte vectors in `tools/protocol-vectors.json` and `08-wire-contract.md`.

To read or check it:

```sh
git worktree add ../v1-protocol-rev4 4863fec4167b3da1900f13be598b2d911a2c7df2
cd ../v1-protocol-rev4
nix develop --command bash tools/check-all.sh
```

## What this directory keeps beside it

| File | Contents |
|---|---|
| [`v1-cited-declarations.txt`](v1-cited-declarations.txt) | The `BtcPolicy` names that `ADR-0001` to `ADR-0029` and the frozen evidence files cite. The citation gate accepts these names there and nowhere else |
| [`v1-quoted-requirements.md`](v1-quoted-requirements.md) | The revision `4` bodies of the requirements those records quote in words the current requirement no longer carries |
| [`research/`](research/) | The evidence files that concern the v1 formal layer alone, its proof record included |

The v1 theorems say nothing about Protocol v2. Its own laws are in
[`docs/research/proof-boundaries.md`](../research/proof-boundaries.md).
