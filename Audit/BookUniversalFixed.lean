import Audit.BookUniversalProof
namespace Obligations.Audit.BookFill.Universal
open Consistency Composition BookReadings BookChronology Identity Events Origin Documents
open Paragraphs BookSuretyPayment Sales.Timed
variable {P I : Type} [DecidableEq P] {r : Profile}
variable {a : Archive P} (f : Policy P)

variable {rows : List (Sales.Notice String)} (ds : I → Issue a rows sarbash)
local notation "D" => fun i => after f (ds i)
local notation "C" => collection D
local notation "H" => historiesFrom C
local notation "M" => simultaneous105 C (links C) H (ties (sources D))
local notation "Z" => restrict D H


def passes (relation : I → I → Prop) :=
  ∀ u, (M).admissible u → Witness (Fixed.shared ds f relation) u Z

theorem same_solution (relation : I → I → Prop) :
    passes f ds relation ↔ JointlyRealizable (Fixed.shared ds f relation) := by
  constructor
  · exact fun h u ok => ⟨_,h u ok⟩
  intro test u ok
  have paired := (Fixed.shared105 ds f relation).mp test
  have w := notice_witness f ds u ok
  refine ⟨⟨w.1,?_⟩,w.2⟩
  intro k l link key
  obtain ⟨terms,eq⟩ := (Fixed.pair_exact ds f _ _ key).mpr (paired _ _ link key)
  have doc := document_reply ds f u Z w
  exact ⟨terms,(doc k).trans ((congrArg encoded eq).trans (doc l).symm)⟩

theorem raw_exact (ids : List I) (edge : I → I → Bool) (vs : I → Fixed.Input P)
    (h : Fixed.describes ds f vs) (all : ∀ i, i ∈ ids) :
    passes f ds (fun i j => edge i j = true) ↔ Fixed.check ids edge vs rows = [] :=
  (same_solution f ds _).trans (Fixed.check105 ds f ids edge vs h all)

end Obligations.Audit.BookFill.Universal
