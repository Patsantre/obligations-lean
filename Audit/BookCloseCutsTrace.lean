import Audit.BookCloseCutsFile
namespace Obligations.Audit.BookCloseCuts
open IndependentGuarantee IndependentGuarantee.Variation IndependentGuarantee.Termination
open BookPauseCuts BookReviewCuts

set_option maxHeartbeats 6000000
set_option maxRecDepth 8192
set_option quotPrecheck false

open IndependentGuarantee.Examination BookExamination

def screened {K P : Type} [DecidableEq K] [DecidableEq P]
    (f : Variation.File K P) (id : K) (t : Moment) (m : Recourse K P) :
    Except Examination.Issue (Recovery P K) := do
  let raw ← selectFiling f id t
  let b ← bundle raw t
  let g ← f.originalTerms |>.mapError Examination.Issue.caseData
  let view := normalized f g id raw b
  let .complete time _ ← (view.filingStatus id t).mapError Examination.Issue.caseData
    | throw (.caseData .paymentRecord)
  (view.recovery {m with demands := [⟨(contents b).demandAt time,time.withinDay⟩]} t).mapError
    Examination.Issue.caseData

def checkedRecovery (f : Variation.File Nat Nat) (a : Nat) :=
  (screened f 17 later (mandate a)).map fun r => r.regular + r.bySeparatePermission + r.byAgreement

theorem screenedPayments :
    checkedRecovery (paid 17) 0 = .ok 17 ∧
    checkedRecovery (ordered 18) 17 = .ok 17 ∧
    checkedRecovery (ordered 18) 18 = .ok 18 ∧
    checkedRecovery BookCloseCuts.disputed 0 = .error (.caseData .paymentRecord) :=
  ⟨rfl,rfl,rfl,rfl⟩

theorem requiresComplete {K P : Type} [DecidableEq K] [DecidableEq P]
    (f : Variation.File K P) (id : K) (t : Moment) (m : Recourse K P)
    (raw : Presentation.Filing K P) (g : Terms K P) (b : BundleValue K P)
    (sel : selectFiling f id t = .ok raw) (ok : bundle raw t = .ok b)
    (terms : f.originalTerms = .ok g) (r : Examination.Report K P)
    (ex : examine f id [] t = .ok (some r)) (v : Recovery P K)
    (h : screened f id t m = .ok v) :
    ∃ u w, r.documentary = .complete u w := by
  have form := (alignedReport f id t g raw b [] r sel terms ok ex).2
  simp only [screened,sel,ok,terms,Except.mapError,bind,Except.bind,form] at h
  cases e : r.documentary <;> simp [e] at h ⊢

end Obligations.Audit.BookCloseCuts
