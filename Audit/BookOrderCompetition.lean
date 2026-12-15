import Audit.BookOrderArrangements
namespace Obligations.Audit.BookFill.Sales.Timed.OrderAudit
open Consistency Composition BookReadings BookChronology Identity Events Surety Origin
variable {P I K : Type} [DecidableEq P]
namespace Timeline
namespace Portfolio
variable {a : Archive P} {rows : List (Notice String)}
variable (ds : I → Draft a rows) (policy : Policy P)
    (vs : I → Input P) (ids : List I)

def stamp (v : Input P) := assignment v.deal.effective (reference v)
def demands (vs : I → Input P) (order : List I) :=
  sequenceEdges (order.map (stamp ∘ vs))

def lotOf (e : Fixed.Entry P) : Sale :=
  ⟨Fixed.remaining e, min e.terms.2.2.2.2.2 (Fixed.remaining e)⟩

def group (vs : I → Input P) (order : List I) (i : I) :=
  order.filter fun k => decide ((vs k).debt = (vs i).debt ∧ (vs k).paid = (vs i).paid)

def collect (es : I → Option (Fixed.Entry P)) (vs : I → Input P) (order : List I) (i : I) :=
  (group vs order i).filterMap fun k => (es k).map lotOf

def enough (es : I → Option (Fixed.Entry P)) (vs : I → Input P) (order : List I) :=
  order.all fun i => match es i with
    | none => false
    | some e => test e.pool.surety (collect es vs order i)

def funded (es : I → Fixed.Entry P) (vs : I → Input P) (order : List I) :=
  ∀ i ∈ order, ledger (es i).pool.surety 0 ((group vs order i).map (lotOf ∘ es))

theorem enough_exact (h : filed ds policy vs) (order : List I) :
    enough (entry a.journal rows vs) vs order = true ↔ funded (proposed ds policy) vs order := by
  have eq (xs : List I) :
      (xs.filterMap fun k => (some (proposed ds policy k)).map lotOf) =
        xs.map (lotOf ∘ proposed ds policy) := by
    induction xs with
    | nil => rfl
    | cons x xs ih =>
      exact congrArg (List.cons (lotOf (proposed ds policy x))) ih
  simp only [enough,List.all_eq_true,entry_eq ds policy vs h,collect,eq,test_exact,funded]

def checkOrder (j : Journal String P) (rows : List (Notice String)) (vs : I → Input P)
    (ids order : List I) :=
  enough (entry j rows vs) vs order &&
    (orderedAudit j rows vs (fun _ _ => true) ids (demands vs order) == some true)

def checkBook (j : Journal String P) (rows : List (Notice String)) (vs : I → Input P)
    (ids : List I) :=
  if ready j rows vs ids then
    some ((arrangements (unique vs ids)).any (checkOrder j rows vs ids))
  else none

def viable :=
  ∃ order, Reorder (unique vs ids) order ∧ funded (proposed ds policy) vs order ∧
    mandated ds policy vs (fun _ _ => true) (demands vs order)

theorem competition105 (h : filed ds policy vs) (cover : ∀ i, i ∈ ids) :
    checkBook a.journal rows vs ids = some true ↔ viable ds policy vs ids := by
  have ok : ready a.journal rows vs ids = true := by
    simp [ready,List.all_eq_true,read_filed ds policy vs h]
  simp only [checkBook,ok,if_true,Option.some.injEq,List.any_eq_true,
    arrangements_exact,checkOrder,Bool.and_eq_true,enough_exact ds policy vs h,
    beq_iff_eq,mandated105 ds policy vs _ ids _ h cover,viable]
end Portfolio
end Timeline
end Obligations.Audit.BookFill.Sales.Timed.OrderAudit
