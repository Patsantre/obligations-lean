import Audit.BookFixedScan
import Audit.BookOrderFiled
namespace Obligations.Audit.BookFill.Sales.Timed.OrderAudit
open Consistency Composition BookReadings BookChronology Identity Events Surety Origin
variable {P I K : Type} [DecidableEq P]
variable {a : Archive P} {rows : List (Notice String)}
variable (ds : I → Draft a rows) (key : I → Lot → K) (policy : Policy P)
variable (vs : I → Input P)

variable (ids : List I) (edge : I → I → Bool)
def mutually (j : Journal String P) (rows : List (Notice String)) (vs : I → Input P)
    (ids : List I) (edge : I → I → Bool) :=
  ids.all fun i => ids.all fun l => !edge i l ||
    Fixed.pass (entry j rows vs i) (entry j rows vs l)

theorem mutually_exact (h : filed ds policy vs) (cover : ∀ i, i ∈ ids) :
    mutually a.journal rows vs ids edge = true ↔
      Fixed.consistent (fun i l => edge i l = true) (proposed ds policy) := by
  simp only [mutually,List.all_eq_true,entry_eq ds policy vs h,Fixed.pass,Bool.or_eq_true,
    Fixed.agrees_exact]
  constructor
  · intro test i l link
    exact (test i (cover i) l (cover l)).resolve_left (by simp [link])
  intro good i _ l _
  cases e : edge i l with
  | false => exact .inl rfl
  | true => exact .inr (good i l e)

variable [DecidableEq K]
def check (j : Journal String P) (rows : List (Notice String)) (vs : I → Input P)
    (key : I → Lot → K) (ids : List I) (edge : I → I → Bool) :=
  (verify j rows vs key ids).map fun found => found && mutually j rows vs ids edge

theorem check105 (h : filed ds policy vs) (cover : ∀ i, i ∈ ids) :
    check a.journal rows vs key ids edge = some true ↔
      shared ds key policy (fun i l => edge i l = true) := by
  rw [shared105 _ _ _ _ _ (filed_linked ds policy vs h) cover,← mutually_exact _ _ _ _ _ h cover]
  unfold check
  cases verify a.journal rows vs key ids <;> simp [Option.map]

theorem check_all (h : filed ds policy vs) :
    shared ds key policy (fun i l => edge i l = true) ↔
      ∀ js : List I, check a.journal rows vs key js edge = some true := by
  have one (js : List I) : check a.journal rows vs key js edge = some true ↔
      verify a.journal rows vs key js = some true ∧ mutually a.journal rows vs js edge = true := by
    unfold check
    cases verify a.journal rows vs key js <;> simp [Option.map]
  rw [shared_exact,← realization,global ds key vs (filed_linked ds policy vs h)]
  simp only [one,mutually,List.all_eq_true,entry_eq ds policy vs h,Fixed.pass,Bool.or_eq_true,
    Fixed.agrees_exact]
  constructor
  · rintro ⟨ok,good⟩ js
    refine ⟨ok js,?_⟩
    intro i _ l _
    cases e : edge i l with
    | false => exact .inl rfl
    | true => exact .inr (good i l e)
  intro all
  refine ⟨fun js => (all js).1,?_⟩
  intro i l hit
  exact ((all [i,l]).2 i (by simp) l (by simp)).resolve_left (by simp [hit])
end Obligations.Audit.BookFill.Sales.Timed.OrderAudit
