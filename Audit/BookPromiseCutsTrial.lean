import Audit.BookPromiseCutsShared
namespace Obligations.Audit.BookPromiseCuts
open IndependentGuarantee BookPromise
set_option maxHeartbeats 4000000
set_option maxRecDepth 8192
set_option quotPrecheck false
variable {K P : Type} [DecidableEq K] [DecidableEq P]

open BookDischargeCuts

def paper (issuer : Issuer) (q : Option (Quantity Nat)) : Document Nat Nat where
  id := 100
  issuerKind := issuer
  writing := ⟨.paper,true,some 2⟩
  issueDate := some 1
  principal := some 1
  beneficiary := some 0
  guarantor := some 2
  secured := some 1
  subject := .money 7
  quantity := q
  validity := some {expiry := .dated 30}
  callEvent := some 11

def unknown : Feed Nat := fun _ _ => none
def trial (d : Document Nat Nat) (x : Nat) :=
  compareAmounts d bond.terms (BookWarningCuts.dispute bond 1 1 0 20) 7 15 bond.ledger unknown x 15

def indexed (i : Issuer) := paper i (some (.subtract (.fixed 25) (.observed 9)))

theorem alternatives (x : Nat) :
    trial (indexed .bank) x = some (.independent,25-x,25-x) ∧
    trial (indexed .other) x = some (.surety,min 20 (25-x-2),min 15 (25-x-2)) :=
  ⟨rfl,rfl⟩

theorem threshold (x : Nat) :
    (∃ n, trial (indexed .other) x = some (.surety,n,n)) ↔ 8 ≤ x := by
  rw [(alternatives x).2]
  simp
  omega

theorem noLimit :
    trial (paper .bank none) 0 = none ∧ trial (paper .other none) 0 = some (.surety,20,15) :=
  ⟨rfl,rfl⟩

end Obligations.Audit.BookPromiseCuts
