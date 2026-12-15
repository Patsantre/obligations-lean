import Audit.BookOrderMixedStageSlice
namespace Obligations.Audit.BookFill.Sales.Timed.OrderAudit.Timeline.Mixed
open Consistency Composition BookReadings BookChronology Identity Events Surety Origin
variable {P I J : Type} [DecidableEq P]
set_option maxRecDepth 8192
set_option maxHeartbeats 850000
namespace Proceedings
open Setoff SetoffOrderAgreement

variable {a : Archive P} {rows : List (Notice String)}
variable (ds : I → Draft a rows) (policy : Policy P) (vs : I → Input P)
  (edge : I → I → Bool) (rules : J → Constraint)
local notation "F" => fits ds policy vs edge rules
local notation "K" => keyOf vs (reference ∘ vs)
local notation "T" => proposed ds policy
local notation "S" => slice ds policy vs edge rules

def patternTest (ks : List Edge) (g : Relation) : Constraint where
  reads := ks
  run := fun f => ks.all fun e => decide (f e = g e)
  stable := by
    intro f u eq
    apply Bool.eq_iff_iff.mpr
    simp only [List.all_eq_true,decide_eq_true_eq]
    exact ⟨fun h e m => (eq e m).symm.trans (h e m),fun h e m => (eq e m).trans (h e m)⟩

theorem finitePatterns (h : filed ds policy vs) (ks : List Edge) (gs : List Relation) :
    ∃ ids js, ∀ g ∈ gs, (∃ r, S ids js r ∧ (patternTest ks g).run r = true) →
      ∃ r, F r ∧ (patternTest ks g).run r = true := by
  induction gs with
  | nil => exact ⟨[],[],by simp⟩
  | cons g gs ih =>
    obtain ⟨ids,js,old⟩ := ih
    by_cases good : ∃ r, F r ∧ (patternTest ks g).run r = true
    · refine ⟨ids,js,?_⟩
      intro f m
      rcases List.mem_cons.mp m with rfl|k
      · exact fun _ => good
      exact old f k
    rw [sliceCompact _ _ _ _ _ h] at good
    obtain ⟨is',no⟩ := Classical.not_forall.mp good
    obtain ⟨js',bad⟩ := Classical.not_forall.mp no
    refine ⟨ids ++ is',js ++ js',?_⟩
    rintro f m ⟨r,fit,yes⟩
    rcases List.mem_cons.mp m with rfl|k
    · exact (bad ⟨r,shrink _ _ _ _ _ (fun _ n => List.mem_append_of_mem_right _ n)
        (fun _ n => List.mem_append_of_mem_right _ n) fit,yes⟩).elim
    exact old f k ⟨r,shrink _ _ _ _ _ (fun _ n => List.mem_append_of_mem_left _ n)
      (fun _ n => List.mem_append_of_mem_left _ n) fit,yes⟩

theorem finiteBasis (h : filed ds policy vs) (ks : List Edge) :
    ∃ ids js, ∀ r, S ids js r → ∃ u, F u ∧ ∀ e ∈ ks, u e = r e := by
  obtain ⟨ids,js,ok⟩ := finitePatterns ds policy vs edge rules h ks (choices ks)
  refine ⟨ids,js,?_⟩
  intro r m
  obtain ⟨g,k,eq⟩ := covers ks r
  have yes : (patternTest ks g).run r = true := by
    simp only [patternTest,List.all_eq_true,decide_eq_true_eq]
    exact fun e p => (eq e p).symm
  obtain ⟨u,n,same⟩ := ok g k ⟨r,m,yes⟩
  simp only [patternTest,List.all_eq_true,decide_eq_true_eq] at same
  exact ⟨u,n,fun e p => (same e p).trans (eq e p)⟩

end Proceedings

end Obligations.Audit.BookFill.Sales.Timed.OrderAudit.Timeline.Mixed
