import Audit.BookPointClaimsTitle
import Obligations.AssignmentSettlementExamples
namespace Obligations.Audit.BookPointClaims
open ClaimTransfer
open Surety (Moment)
variable {K P I : Type} [DecidableEq K] [DecidableEq P] [DecidableEq I]
set_option maxHeartbeats 1200000

theorem price (p : Bargain.Consideration I) (n : Nat) (known : p.total = some n) :
    p.balance = some (n-p.received) ∧ p.excess = some (p.received-n) ∧
    n + (p.received-n) = p.received + (n-p.received) := by
  simp [Bargain.Consideration.balance,Bargain.Consideration.excess,known]
  omega

theorem agreed (c : Bargain.Contract K P I) (f : Bargain.Facts K P I)
    (k : K) (a t u : Moment) (p : Bargain.Consideration I) (clock : Future.Clock K)
    (law : c.statute = none) (h : c.closing = .underContract clock) :
    c.release f k a t u p = .ok ⟨.contract,clock⟩ := by
  simp [Bargain.Contract.release,law,h,pure,Except.pure,bind,Except.bind]

def checkRight (present : Bool) (units : Nat) (day : Nat) :=
  let b := AssignmentSettlementExamples.automobile
  let r := b.rights.head?.get (by decide)
  let c : Warranty.Case String String String :=
    {book := {b with rights := if present then b.rights else [],
                      contract := {b.contract with description := {selection := .named r.claim.id}}}
     deal := b.contract.id,version := b.contract.version,right := r.claim.id,
     promisedUnits := some units, inventoryThrough := ⟨25,18⟩}
  (c.review ⟨day,18⟩ ⟨25,18⟩).map fun x => (x.phase,x.breaches.map Prod.fst)

theorem missing :
    checkRight false 9000 6 = .ok (.awaitingTransfer,[]) ∧
    checkRight false 9000 7 = .ok (.reviewed,[.absent]) := by exact ⟨rfl,rfl⟩

theorem insufficient :
    checkRight true 9000 20 = .ok (.reviewed,[]) ∧
    checkRight true 10000 20 = .ok (.reviewed,[.insufficient]) := by exact ⟨rfl,rfl⟩

theorem third (a : DebtAssumption.Agreement K P) (f : DebtAssumption.Facts K P)
    (x : P) (t u : Moment) (k : Formality.Knowledge)
    (h : x = a.ref.creditor ∨ x = a.ref.original ∨ x = a.ref.incoming) :
    a.registration f x t u k = .error .scope := by
  rcases h with h|h|h <;> simp [DebtAssumption.Agreement.registration,h,bind,Except.bind,throw,MonadExceptOf.throw]

end Obligations.Audit.BookPointClaims
