import Audit.BookIntakeForm
namespace Obligations.Audit.BookFill.Intake
open Consistency Composition Paragraphs ParagraphSources RegistryIdentity BookReadings BookChronology
open BookSuretyPayment
open Surety (Moment ConsecutivePayments PostedPayments)
variable {Id Party : Type} [DecidableEq Id] [DecidableEq Party]


namespace Desk
variable {Bank I : Type} [DecidableEq Bank]
set_option maxHeartbeats 600000

variable (zs : I → Form Party Bank) (held : I → Bool) (r : Profile)

def solution :=
  ∃ ps : I → Documents Party Bank, (∀ i, describes (zs i) (ps i)) ∧ unified ps held r

def test (i j : I) :=
  match readForm (zs i),readForm (zs j) with
  | some p,some q =>
    openTwo (fun b : Bool => if b then q else p)
      (fun b : Bool => if b then held j else held i) r false true
  | _,_ => false

theorem test_eq (ps : I → Documents Party Bank) (same : ∀ i, describes (zs i) (ps i)) (i j : I) :
    test zs held r i j = openTwo ps held r i j := by
  rw [test,(read_exact _ _).mpr (same i),(read_exact _ _).mpr (same j)]
  rfl

theorem total : solution zs held r ↔ ∀ i j, test zs held r i j = true := by
  constructor
  · rintro ⟨ps,same,good⟩ i j
    rw [test_eq _ _ _ _ same]
    exact necessary _ _ _ good i j
  intro valid
  have found (i : I) : ∃ p, describes (zs i) p := by
    have single := valid i i
    cases e : readForm (zs i) with
    | none => simp [test,e] at single
    | some p => exact ⟨p,(read_exact _ _).mp e⟩
  let ps := fun i => (found i).choose
  have same (i) : describes (zs i) (ps i) := (found i).choose_spec
  refine ⟨ps,same,(unified_exact ps held r (fun i => (same i).2.2)).mpr ?_⟩
  intro i j
  rw [← test_eq zs held r ps same]
  exact valid i j

def check (ids : List I) := ids.all fun i => ids.all fun j => test zs held r i j

theorem every (ids : List I) (cover : ∀ i, i ∈ ids) :
    check zs held r ids = true ↔ solution zs held r := by
  rw [total]
  simp only [check,List.all_eq_true]
  exact ⟨fun h i j => h i (cover i) j (cover j),fun h i _ j _ => h i j⟩

theorem primary105 (ids : List I) (cover : ∀ i, i ∈ ids) :
    check zs held sarbash ids = true ↔ solution zs held sarbash :=
  every zs held sarbash ids cover

end Desk
end Obligations.Audit.BookFill.Intake
