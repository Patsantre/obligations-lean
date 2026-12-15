import Audit.BookOrderRead
namespace Obligations.Audit.BookFill.Sales.Timed.OrderAudit
open Consistency Composition BookReadings BookChronology Identity Events Surety Origin
variable {P I K : Type} [DecidableEq P]
variable (j : Journal String P) (rows : List (Notice String))
variable (vs : I → Input P) (key : I → Lot → K)

def ready (ids : List I) := ids.all fun i => (parse j rows (vs i)).isSome

def readAt (i : I) := match parse j rows (vs i) with
  | none => none
  | some t => some (observed (vs i) (key i) t)

def details (i : I) :=
  (readAt j rows vs key i).getD ⟨[],(vs i).deal.effective,key i,0⟩

variable [DecidableEq K] (ids : List I)

def verify : Option Bool :=
  if ready j rows vs ids then some (passes (details j rows vs key) ids) else none

theorem absent :
    verify j rows vs key ids = none ↔ ∃ i ∈ ids, parse j rows (vs i) = none := by
  simp only [verify,ready,List.all_eq_true]
  split
  · rename_i yes
    refine iff_of_false (by simp) ?_
    rintro ⟨i,m,e⟩
    have ok := yes i m
    rw [e] at ok
    contradiction
  rename_i no
  obtain ⟨i,miss⟩ := Classical.not_forall.mp no
  obtain ⟨m,ne⟩ := Classical.not_forall.mp miss
  refine iff_of_true rfl ⟨i,m,?_⟩
  cases e : parse j rows (vs i) with
  | none => rfl
  | some t => exact (ne (by rw [e]; rfl)).elim

theorem verify_exact :
    verify j rows vs key ids = some true ↔ ∃ f, ∀ i ∈ ids, confirms j rows (vs i) (key i) f := by
  by_cases ok : ready j rows vs ids = true
  · rw [verify,if_pos ok,Option.some.injEq,passes_exact]
    have eq (i) (m : i ∈ ids) (f) :
        accepts (details j rows vs key i) f ↔ confirms j rows (vs i) (key i) f := by
      have present := List.all_eq_true.mp ok i m
      cases h : parse j rows (vs i) with
      | none => rw [h] at present; contradiction
      | some t =>
        rw [read_back _ _ _ _ _ _ h]
        simp only [details,readAt,h,Option.getD]
    exact ⟨fun ⟨f,h⟩ => ⟨f,fun i m => (eq i m f).mp (h i m)⟩,
      fun ⟨f,h⟩ => ⟨f,fun i m => (eq i m f).mpr (h i m)⟩⟩
  rw [verify,if_neg ok]
  refine iff_of_false (by simp) ?_
  rintro ⟨f,all⟩
  apply ok
  apply List.all_eq_true.mpr
  intro i m
  obtain ⟨t,h,_⟩ := (confirmed ..).mp (all i m)
  rw [h]
  rfl
end Obligations.Audit.BookFill.Sales.Timed.OrderAudit
