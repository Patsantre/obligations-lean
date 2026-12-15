import Audit.BookTraceLoanAtlasInput
namespace Obligations.Audit.BookFill.Intake
open Consistency Composition Paragraphs ParagraphSources RegistryIdentity BookReadings BookChronology
open BookSuretyPayment
open Surety (Moment ConsecutivePayments PostedPayments)
variable {Id Party : Type} [DecidableEq Id] [DecidableEq Party]

namespace OriginTrace
open Origin Versions
variable {Bank : Type} [DecidableEq Bank] (z : Packet Party Bank)
set_option maxHeartbeats 800000
set_option maxRecDepth 8192


namespace Capital
open Surety.Deadline Surety.Lifecycle

namespace Atlas
open Versions.Catalog Identity

variable {I J : Type} (fs : I → Desk.Form Party Bank) (held : I → Bool)
  (test : (I → Cash → Nat) → Bool) (ids : List I)
  (source : J → I) (xs : J → Input) (p : J → Protected) (js : List J)

def requests (j : J) : Request :=
  (read (fs (source j)) (xs j)).getD ⟨⟨0,0,0,0⟩,⟨0,0⟩,⟨0,0⟩,()⟩

local notation "U" => requests fs source xs

def checked := js.all fun j => Due.ready (fs (source j)) (xs j).contract

def screen :=
  checked fs source xs js && passes U p js fs held test ids

def joint (g : Question → Reply) :=
  ∃ (k : Desk.Register) (rule : PolicyByFacts),
    (∀ i, inRegister sarbash k (fs i) (held i)) ∧
    test (OriginTrace.totals fs) = true ∧ serves Party Bank k rule g ∧
    ∀ j, ∃ q n, read (fs (source j)) (xs j) = some q ∧ g (issue q) = decisionOf n ∧
      (p j).confirmed ≤ n ∧ n ≤ (p j).confirmed + (p j).undecided

theorem decoded (cover : ∀ j, j ∈ js) (h : checked fs source xs js = true) (j : J) :
    read (fs (source j)) (xs j) = some (U j) := by
  have ok := (List.all_eq_true.mp h) j (cover j)
  rw [← read_some] at ok
  unfold requests
  cases e : read (fs (source j)) (xs j) <;> simp [e] at ok ⊢

theorem joint_exact (cover : ∀ j, j ∈ js) (g : Question → Reply) :
    joint fs held test source xs p g ↔ checked fs source xs js = true ∧
      ∃ k rule, model U p fs held test k rule g := by
  constructor
  · rintro ⟨k,rule,inside,cash,h,all⟩
    constructor
    · apply List.all_eq_true.mpr
      intro j _
      obtain ⟨q,_,e,_⟩ := all j
      rw [← read_some,e]
      rfl
    refine ⟨k,rule,inside,cash,h,?_⟩
    intro j
    obtain ⟨q,n,e,a,b⟩ := all j
    exact ⟨n,by simpa [requests,e] using a,b⟩
  rintro ⟨valid,k,rule,inside,cash,h,obs⟩
  refine ⟨k,rule,inside,cash,h,?_⟩
  intro j
  obtain ⟨n,a,b⟩ := obs j
  exact ⟨_,n,decoded _ _ _ _ cover valid j,a,b⟩

theorem screen_exact (files : ∀ i, i ∈ ids) (cover : ∀ j, j ∈ js) :
    screen fs held test ids source xs p js = true ↔ ∃ g, joint fs held test source xs p g := by
  rw [screen,Bool.and_eq_true]
  constructor
  · rintro ⟨valid,ok⟩
    have admitted j := read_valid _ _ _ (decoded _ _ _ _ cover valid j)
    obtain ⟨k,rule,g,_,h,_⟩ := simultaneous _ _ _ _ _ _ _ files cover admitted ok
    exact ⟨g,(joint_exact _ _ _ _ _ _ _ cover _).mpr ⟨valid,k,rule,h⟩⟩
  rintro ⟨g,good⟩
  obtain ⟨valid,k,rule,inside,cash,h⟩ := (joint_exact _ _ _ _ _ _ _ cover _).mp good
  have admitted j := read_valid _ _ _ (decoded _ _ _ _ cover valid j)
  exact ⟨valid,(passes_exact _ _ _ _ _ _ _ files cover).mpr
    ⟨⟨k,inside⟩,cash,consistent _ _ (sound_of _ _ _ _ _ h) h.2 admitted⟩⟩
end Atlas
end Capital
end OriginTrace
end Obligations.Audit.BookFill.Intake
