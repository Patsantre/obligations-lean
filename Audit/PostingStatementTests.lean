import Audit.PostingStatement
import Audit.MixedPriceTests

namespace Obligations.Audit.PostingStatementTests
open PostingStatement AssignedSetoff PostingReady
open MixedPriceTests (transferred)
open SellerSetoffTests (request)

set_option maxRecDepth 8192
set_option maxHeartbeats 6000000

def input : AssignedBar.Input String Unit :=
  let n := {request.notice with passive := transferred.price,recipient := "Ф"}
  ⟨⟨transferred,request.other,request.basis,n,[]⟩,⟨4,0⟩,⟨4,0⟩,(.sarbash2016,.unresolved)⟩

private def get {α ε : Type} (x : Except ε α)
    (_h : (match x with | .ok _ => true | .error _ => false) = true) : α :=
  match x with
  | .ok a => a
  | .error _ => False.elim (by contradiction)

noncomputable def facts : Facts input where
  date := ⟨rfl,rfl⟩
  ok := ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩
  s := get (transferred.chain.atTime input.cut) rfl
  state := rfl
  g := ⟨⟨2,0⟩,⟨200,700⟩⟩
  d := (get (transferred.snapshot input.cut) rfl).2
  snap := rfl
  addr := rfl
  valid := rfl
  live := rfl
  counter := get (request.other.findDuty request.notice.active.target) rfl
  find := rfl
  order := rfl
  opened := rfl
  asked := ⟨0,300⟩
  range := ⟨0,1000⟩
  active := rfl
  passive := rfl
  dates := get (ClaimTransfer.Defences.originalNoticeDates transferred.chain input.cut {}) rfl
  calendar := rfl

noncomputable def ledger := get (Setoff.postAssigned (AssignedExecution.book input facts.d)
  (limited input.history.notice ⟨0,300⟩ ⟨200,700⟩) "Ф" input.cut) rfl

theorem posted : admissible facts ledger := by
  refine ⟨⟨rfl,?_⟩,?_⟩
  · intro diff
    exact False.elim (diff rfl)
  · change 300 ≤ 400
    decide

theorem amount : ledger.applied input.history.notice.id = 300 := by rfl

theorem reports : ∃ r report, AssignedExecution.shared input r ∧ r.ledger = ledger ∧
    AssignedSlices.read input r = .ok report ∧ CoveredStatement.report input r = some report ∧
    AssignedCoverage.priceRead input r = .ok 350 ∧ CoveredStatement.exact r report := by
  obtain ⟨r,report,shared,eq,h,same,_,parts⟩ := (statement facts ledger).mp posted
  refine ⟨r,report,shared,eq,h,same,?_,parts⟩
  unfold AssignedCoverage.priceRead
  rw [eq]
  rfl

theorem rejectEmpty : ¬ admissible facts {ledger with entries := []} := by
  intro empty
  have eq := unique facts ledger _ posted empty
  have diff := congrArg (fun x => x.applied input.history.notice.id) eq
  change 300 = 0 at diff
  contradiction

end Obligations.Audit.PostingStatementTests
