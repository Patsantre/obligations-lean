import Audit.BookReviewCutsClock
namespace Obligations.Audit.BookReviewCuts
open IndependentGuarantee IndependentGuarantee.Presentation IndependentGuarantee.Examination
open Surety (Moment)
set_option maxHeartbeats 5000000
set_option maxRecDepth 8192
set_option quotPrecheck false

open BookExamination

variable {K P : Type} [DecidableEq K] [DecidableEq P]

def reconciled (f : Variation.File K P) (id : K) (events : List (Examination.Entry K P)) (t : Moment) :=
  (examine f id events t).map fun report => report.map fun r => (r.documentary,r.outstanding)

def fromPaper (f : Variation.File K P) (id : K) (t : Moment) := do
  let form ← f.filingStatus id t
  let balance ← f.claimFiling id t
  return (form,balance)

theorem replay (f : Variation.File K P) (id : K) (t : Moment) (g : Terms K P)
    (raw : Filing K P) (b : BundleValue K P) (events : List (Examination.Entry K P))
    (r : Report K P) (sel : selectFiling f id t = .ok raw)
    (terms : f.originalTerms = .ok g) (ok : bundle raw t = .ok b)
    (result : examine f id events t = .ok (some r)) :
    reconciled f id events t = .ok (some (r.documentary,r.outstanding)) ∧
    fromPaper (normalized f g id raw b) id t = .ok (r.documentary,r.outstanding) := by
  obtain ⟨bal,form⟩ := alignedReport f id t g raw b events r sel terms ok result
  rw [reconciled,result,fromPaper,form]
  simp [bind,Except.bind,pure,Except.pure,Except.map,bal]

def feed (f : Variation.File Nat Nat) := reconciled f 17 [decision] now

theorem samples :
    feed normal = .ok (some (.complete ⟨30,5⟩ ⟨32,1⟩,some claim)) ∧
    feed excluded = .ok (some (.defective .ground,none)) ∧
    feed disputed = .error .enclosuresUnproved ∧
    feed late = .ok (some (.outsidePeriod,none)) ∧
    feed byReceipt = .ok (some (.outsidePeriod,none)) ∧
    feed shortAct = .ok (some (.defective (.missing 8),none)) := by
  exact ⟨rfl,rfl,rfl,rfl,rfl,rfl⟩

def notice (t : Moment) (actions : List Examination.Task) : Notice Nat Nat :=
  ⟨100,17,2,1,t,actions⟩
def sent := [notice ⟨31,1⟩ [.notify,.copyRequest,.copyAnnex 1 0]]
def forwarded := sent ++ [notice ⟨32,1⟩ [.copyAnnex 1 0]]
def obligations (events : List (Notice Nat Nat)) :=
  (noticeToPrincipal normal 17 events now).map NoticeReport.duties

theorem sequence :
    obligations sent = .ok [⟨.notify,⟨31,1⟩,some ⟨31,1⟩⟩,⟨.copyRequest,⟨31,1⟩,some ⟨31,1⟩⟩,
      ⟨.copyAnnex 1 0,⟨32,1⟩,none⟩] ∧
    obligations forwarded = .ok [⟨.notify,⟨31,1⟩,some ⟨31,1⟩⟩,⟨.copyRequest,⟨31,1⟩,some ⟨31,1⟩⟩,
      ⟨.copyAnnex 1 0,⟨32,1⟩,some ⟨32,1⟩⟩] := ⟨rfl,rfl⟩

theorem prompt (last : Option Moment) :
    promptnessFrom ⟨32,1⟩ none now none = .needsFacts ∧
    promptnessFrom ⟨32,1⟩ (some ⟨32,1⟩) now last = .timely :=
  ⟨no_cutoff _ _ (by decide),immediate _ _ (by decide) last⟩

end Obligations.Audit.BookReviewCuts
