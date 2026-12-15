import Audit.BookSetoffProofFamily
namespace Obligations.Audit.BookSetoffProof
open AssignedSetoff
open Surety (Moment)
set_option maxRecDepth 8192
set_option maxHeartbeats 2000000
open BookFill.Sales.Timed.OrderAudit.Timeline.Mixed.Proceedings
variable {P : Type} [DecidableEq P]

open BookSetoffNotice (price counter day)
open ClaimTransfer.Statutory (Evidence)

def caseAt (active passive : Evidence) (r : Reading) (t : Moment) (cap : Nat)
    (seen : Moment) : AssignedBar.Input Nat Setoff.Subject :=
  let c := price t 75 true
  let d := counter (day 10)
  let b : Basis Nat := ⟨"source",d.target,day 10,true⟩
  let n : Setoff.Notice Nat := {
    id := "offset",active := {target := d.target,subject := .money "R",term := .onDemand none,limitationExpired := active},
    passive := {c.price with limitationExpired := passive},
    declarant := 10,recipient := 30,delivery := .received 20,limit := some cap}
  ⟨⟨c.denominated,{duties := [d]},b,n,[]⟩,day 20,seen,(r,.unresolved)⟩

def amount (a : AssignedBar.Input Nat Setoff.Subject) :=
  (runAt a).map (Option.map fun o => (o.applied,o.holderRemaining))

def test (e : Evidence) :=
  caseAt e (.decided true (day 2)) .sarbash2016 (day 11) 55 (day 22)

theorem boundary :
    amount (test (.decided false (day 20))) = .ok (some (55,20)) ∧
    amount (test (.decided false ⟨20,1⟩)) = .error (.history (.factNeeded "offset")) ∧
    amount (test (.decided true (day 20))) = .ok (some (0,75)) ∧
    amount (test (.decided true ⟨20,1⟩)) = .error (.history (.factNeeded "offset")) := by
  exact ⟨rfl,rfl,rfl,rfl⟩

theorem material :
    amount (test .pending) = .error (.history (.factNeeded "offset")) ∧
    amount (caseAt .pending .pending .sarbash2016 (day 10) 55 (day 22)) = .ok (some (0,75)) ∧
    amount (caseAt .pending .pending .inclusive322 (day 10) 55 (day 22)) =
      .error (.history (.factNeeded "offset")) := by
  exact ⟨rfl,rfl,rfl⟩
end Obligations.Audit.BookSetoffProof
