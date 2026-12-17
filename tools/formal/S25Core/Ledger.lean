prelude
import S25Core.Transaction
import Init.Omega

namespace S25

structure Reservation where
  member : Digest
  outflow : Nat
  expiry : Nat
  reservedAt : Nat
  exposed : Bool := false
  deriving DecidableEq, BEq, Repr

def ledgerOutflow (entries : List Reservation) : Nat := (entries.map Reservation.outflow).sum

theorem filteredOutflowLe (entries : List Reservation) (keep : Reservation → Bool) :
    ledgerOutflow (entries.filter keep) ≤ ledgerOutflow entries := by
  induction entries with
  | nil => simp [ledgerOutflow]
  | cons entry rest ih =>
    cases h : keep entry <;> simp [ledgerOutflow, h] at ih ⊢ <;> omega

def Reservation.withExposure (r : Reservation) (id : Digest) : Reservation :=
  if r.member == id then { r with exposed := true } else r

theorem exposedKeepsOutflow (entries : List Reservation) (id : Digest) :
    ledgerOutflow (entries.map (fun r => r.withExposure id)) = ledgerOutflow entries := by
  induction entries with
  | nil => rfl
  | cons row rest ih =>
    change (row.withExposure id).outflow + ledgerOutflow (rest.map (fun r => r.withExposure id)) =
      row.outflow + ledgerOutflow rest
    rw [ih]
    unfold Reservation.withExposure
    split <;> rfl

@[req "POL-16"]
structure HotLedger where
  limit : Nat
  rows : List Reservation
  bound : ledgerOutflow rows ≤ limit
  deriving DecidableEq, Repr

instance : BEq HotLedger where
  beq a b := a.limit == b.limit && a.rows == b.rows

def HotLedger.empty (limit : Nat) : HotLedger := ⟨limit, [], Nat.zero_le limit⟩

@[req "POL-16"]
def HotLedger.check (limit : Nat) (rows : List Reservation) : Option HotLedger :=
  if bound : ledgerOutflow rows ≤ limit then some ⟨limit, rows, bound⟩ else none

def HotLedger.filter (ledger : HotLedger) (keep : Reservation → Bool) : HotLedger :=
  ⟨ledger.limit, ledger.rows.filter keep, Nat.le_trans (filteredOutflowLe ledger.rows keep) ledger.bound⟩

def HotLedger.markExposed (ledger : HotLedger) (id : Digest) : HotLedger :=
  ⟨ledger.limit, ledger.rows.map (fun r => r.withExposure id),
    by rw [exposedKeepsOutflow]; exact ledger.bound⟩

end S25
