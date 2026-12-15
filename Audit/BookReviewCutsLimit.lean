import Audit.BookReviewCutsAudit
namespace Obligations.Audit.BookReviewCuts
open IndependentGuarantee IndependentGuarantee.Presentation IndependentGuarantee.Examination
open Surety (Moment)
set_option maxHeartbeats 5000000
set_option maxRecDepth 8192
set_option quotPrecheck false

open BookExamination

def proper (limit days : Option Nat) := file (some true) true .linked .dispatch limit days
def terms (limit days : Option Nat) : Terms Nat Nat :=
  {BookAutonomyCuts.price with assignment := .withoutConsent, presentation := policy .linked .dispatch limit, reviewDays := days}
def packet := letter (some true) true 32
def chosen := make (.atTime ⟨32,1⟩) (.atTime ⟨32,1⟩) false packet
def meets (limit : Option Nat) := ∀ n, limit = some n → 5 ≤ n

variable (limit days : Option Nat)
local notation "F" => proper limit days
local notation "G" => terms limit days

theorem inputs :
    selectFiling F 17 now = .ok packet ∧ (F).originalTerms = .ok G ∧
    bundle packet now = .ok chosen ∧ normalized F G 17 packet chosen = F := by
  exact ⟨rfl,rfl,rfl,rfl⟩

theorem submission :
    (F).filingStatus 17 now = .ok (.complete ⟨30,5⟩ ⟨32,1⟩) ↔ meets limit := by
  have e := BookFiling.timely (policy .linked .dispatch limit) 30 ⟨30,5⟩
  simp only [Nat.lt_irrefl,false_or,true_and,policy] at e
  have h : (F).filingStatus 17 now =
      .ok ((policy .linked .dispatch limit).atFiling 30 ⟨30,5⟩ (.atTime ⟨32,1⟩)) := rfl
  rw [h,Except.ok.injEq,BookFiling.complete_at]
  exact ⟨fun a => e.mp a.1,fun a => ⟨e.mpr a,rfl,rfl⟩⟩

theorem exactDates (x y : Nat) :
    (schedule F 17 now).map dates = .ok (some (x,y)) ↔
      stable packet now chosen ∧ interval F G ⟨32,1⟩ x y := by
  obtain ⟨s,t,b,_⟩ := inputs limit days
  exact clockExact F 17 now G packet chosen ⟨31,1⟩ ⟨32,1⟩ x y s t rfl rfl b rfl

theorem accepted (r : Report Nat Nat) (h : review F = .ok (some r)) :
    (r.documentary = .complete ⟨30,5⟩ ⟨32,1⟩ ↔ meets limit) ∧
    fromPaper F 17 now = .ok (r.documentary,r.outstanding) := by
  obtain ⟨s,t,b,same⟩ := inputs limit days
  have form := (rawAgreement F 17 now G packet chosen [decision] r s t b h same).2
  have eq := (replay F 17 now G packet chosen [decision] r s t b h).2
  rw [same] at eq
  have e := submission limit days
  rw [form,Except.ok.injEq] at e
  exact ⟨e,eq⟩

end Obligations.Audit.BookReviewCuts
