import Audit.BookOrderRetained
namespace Obligations.Audit.BookFill.Sales.Timed.OrderAudit
open Consistency Composition BookReadings BookChronology Identity Events Surety Origin
variable {P I K : Type} [DecidableEq P]
namespace Timeline
namespace Portfolio
variable {a : Archive P} {rows : List (Notice String)}
variable (ds : I → Draft a rows) (policy : Policy P)
    (vs : I → Input P) (ids : List I)

local notation "keysAt" => keyOf vs (reference ∘ vs)

def strictEnough (es : I → Option (Fixed.Entry P)) (vs : I → Input P) (order : List I) :=
  order.all fun i => match es i with
    | none => false
    | some e => strictTest e.pool.surety (collect es vs order i)

def fullCheck (j : Journal String P) (rows : List (Notice String)) (vs : I → Input P)
    (ids : List I) :=
  if ready j rows vs ids then
    some ((arrangements (unique vs ids)).any fun order =>
      strictEnough (entry j rows vs) vs order &&
        (orderedAudit j rows vs (fun _ _ => true) ids (demands vs order) == some true))
  else none

noncomputable def signedSales (r : Relation) (ok : explains ds keysAt r) (xs : List I) :=
  xs.filterMap fun k => (fromDocument (chosen ds keysAt r ok) policy k).map reported

theorem signed_eq (r : Relation) (ok : explains ds keysAt r) (xs : List I) :
    signedSales ds policy vs r ok xs = xs.map (lotOf ∘ proposed ds policy) := by
  unfold signedSales
  simp only [document_sale ds policy vs r ok]
  induction xs with
  | nil => rfl
  | cons i xs ih => exact congrArg (List.cons (lotOf (proposed ds policy i))) ih

def faithful :=
  ∃ order, Reorder (unique vs ids) order ∧
    ∃ (r : Relation) (ok : explains ds keysAt r), chronological r ∧
      (∀ e ∈ demands vs order, r e = true) ∧
      JointlyRealizable (Fixed.shared (chosen ds keysAt r ok) policy (fun _ _ => true = true)) ∧
      ∀ i ∈ order, literal (proposed ds policy i).pool.surety 0
        (signedSales ds policy vs r ok (group vs order i))

theorem strict_enough (h : filed ds policy vs) (order : List I) :
    strictEnough (entry a.journal rows vs) vs order = true ↔
      ∀ i ∈ order, literal (proposed ds policy i).pool.surety 0
        ((group vs order i).map (lotOf ∘ proposed ds policy)) := by
  have eq (xs : List I) :
      (xs.filterMap fun k => (some (proposed ds policy k)).map lotOf) =
        xs.map (lotOf ∘ proposed ds policy) := by
    induction xs with
    | nil => rfl
    | cons x xs ih => exact congrArg (List.cons (lotOf (proposed ds policy x))) ih
  simp only [strictEnough,List.all_eq_true,entry_eq ds policy vs h,collect,eq,strict_exact _ 0]

theorem literal105 (h : filed ds policy vs) (cover : ∀ i, i ∈ ids) :
    fullCheck a.journal rows vs ids = some true ↔ faithful ds policy vs ids := by
  have ok : ready a.journal rows vs ids = true := by
    simp [ready,List.all_eq_true,read_filed ds policy vs h]
  simp only [fullCheck,ok,if_true,Option.some.injEq,List.any_eq_true,
    arrangements_exact,Bool.and_eq_true,strict_enough ds policy vs h,
    beq_iff_eq,mandated105 ds policy vs _ ids _ h cover,mandated,faithful,signed_eq]
  exact ⟨fun ⟨o,m,l,r,k,c,e,j⟩ => ⟨o,m,r,k,c,e,j,l⟩,
    fun ⟨o,m,r,k,c,e,j,l⟩ => ⟨o,m,l,r,k,c,e,j⟩⟩

theorem implies_viable (h : faithful ds policy vs ids) : viable ds policy vs ids := by
  obtain ⟨o,m,r,k,c,e,j,l⟩ := h
  refine ⟨o,m,?_,r,k,c,e,j⟩
  intro i hi
  specialize l i hi
  rw [signed_eq] at l
  exact weak_of_literal _ _ _ l

end Portfolio
end Timeline
end Obligations.Audit.BookFill.Sales.Timed.OrderAudit
