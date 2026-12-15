import Audit.BookChoiceSource
namespace Obligations.Audit.BookFill.Events
open Consistency Composition BookReadings BookChronology Identity
open Surety Security
variable {Id P I : Type} [DecidableEq Id] [DecidableEq P] {r : Profile}
open Origin Documents
open IndependentGuarantee.GuarantorLiability (Interest)
open IndependentGuarantee.BeneficiaryLiability (Shares)

variable {a : Archive P} (ds : I → Trial a r)

def attained (i : I) (x : Option Nat) :=
  ∃ f, joint (applyPolicy ds f) ∧
    ∃ z ∈ menu (applyPolicy ds f i).book, z .penalty = x

theorem attained_exact (i : I) (x : Option Nat) :
    attained ds i x ↔ BookSanctions.allowed (ds i).q x := by
  rw [← exact_at ds i x]
  constructor
  · rintro ⟨f,all,z,h,eq⟩
    exact ⟨f,all,(((applyPolicy ds f i).describes.exact z).mp h).1.symm.trans eq⟩
  rintro ⟨f,all,eq⟩
  obtain ⟨z,h⟩ := nonempty_menu (applyPolicy ds f i).book
  exact ⟨f,all,z,h,(((applyPolicy ds f i).describes.exact z).mp h).1.trans eq⟩

def feasible (asked : I → Prop) (x : I → Option Nat) :=
  (∀ i, asked i → BookSanctions.allowed (ds i).q (x i)) ∧
  ∀ i j, asked i → asked j → courtId (ds i).q = courtId (ds j).q → x i = x j

theorem extend_exact (asked : I → Prop) (x : I → Option Nat) :
    (∃ f, joint (applyPolicy ds f) ∧ ∀ i, asked i → (applyPolicy ds f i).penalty = x i) ↔
      feasible ds asked x := by
  have formula (f : Policy P) (i : I) :
      (applyPolicy ds f i).penalty = decideAmount (ds i).q (f (courtId (ds i).q)) :=
    (ds i).value _ (selection _ (ds i).valid _).1
  constructor
  · rintro ⟨f,all,hit⟩
    refine ⟨fun i hi => (exact_at ds i _).mp ⟨f,all,hit i hi⟩,?_⟩
    intro i j hi hj key
    have read (k) : FromArchive a (applyPolicy ds f k) := (ds k).origin _ _
    have court (k) : (applyPolicy ds f k).court = (ds k).q := (ds k).court _ _
    have id : courtKey (applyPolicy ds f i) = courtKey (applyPolicy ds f j) := by
      unfold courtKey
      rw [court,court]
      exact key
    have eq := same_court a _ read i j id
    rw [court,court] at eq
    rw [← hit i hi,← hit j hj,formula,formula,eq]
  rintro ⟨ok,same⟩
  let _ : ∀ k : CourtId P, Decidable (∃ i, asked i ∧ courtId (ds i).q = k) := fun _ => Classical.propDecidable _
  let f : Policy P := fun k =>
    if h : ∃ i, asked i ∧ courtId (ds i).q = k then x (Classical.choose h) else none
  refine ⟨f,all_choices ds f,?_⟩
  intro i hi
  have ex : ∃ j, asked j ∧ courtId (ds j).q = courtId (ds i).q := ⟨i,hi,rfl⟩
  have pick : f (courtId (ds i).q) = x i := by
    dsimp only [f]
    rw [dif_pos ex]
    exact same _ i (Classical.choose_spec ex).1 hi (Classical.choose_spec ex).2
  rw [formula,pick]
  exact (selection _ (ds i).valid _).2 (ok i hi)

end Obligations.Audit.BookFill.Events
