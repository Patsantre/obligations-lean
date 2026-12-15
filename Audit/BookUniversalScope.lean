import Audit.BookUniversalWorlds
namespace Obligations.Audit.BookFill.Universal
open Consistency Composition BookReadings BookChronology Identity Events Origin Documents
open Paragraphs BookSuretyPayment Sales.Timed
variable {P I : Type} [DecidableEq P] {r : Profile}
variable {a : Archive P} (ds : I → File a r)

local notation "C" => collection ds
local notation "S" => sources ds
local notation "T" => ties S
local notation "L" => links C
local notation "H" => historiesFrom C

theorem oldFacts : consistentFacts (books S) (fun _ => []) :=
  facts a.journal _ (fun i => (ds i).origin.payment)

theorem archive_baseline : baseline C T ↔ missingAgreement S := by
  have move : baseline C T ↔ baseline (books S) T :=
    baseline_equiv (books S) (fun i => (ds i).revision) T
  rw [move,← baseline_iff _ _ (oldFacts ds),← filings_exact _ _ (oldFacts ds)]
  exact archive_exact a S (fun i => (ds i).origin)

theorem court_needed (ok : baseline C T) : agreesCourt ds := by
  obtain ⟨pick,mem,agree⟩ := (picks_iff ..).mp ok
  have fixed (i) : pick i .penalty = (ds i).src.penalty :=
    (((ds i).src.describes.exact _).mp
      ((menu_equiv _ (ds i).revision _).mp (mem i))).1
  intro i j same
  exact (fixed i).symm.trans ((agree i j .penalty same).trans (fixed j))

variable (edge : Portfolio.Links I) (scope : (I → Lawsuits String P) → Prop)
local notation "M" => simultaneous105 C edge scope T

theorem arbitrary105 (live : ∃ h, scope h) :
    JointlyRealizable M ↔ missingAgreement S ∧ worldRanges C edge scope := by
  rw [simultaneous_exact _ _ _ _ live,← finite_iff,← picks_iff,archive_baseline]

theorem uniform105 (live : ∃ h, scope h) (money : uniform ds edge scope) :
    JointlyRealizable M ↔
      ∀ u, (M).admissible u → Witness M u (restrict ds scope) := by
  constructor
  · intro test
    have base := (uniform_iff C edge scope T live money).mp test
    exact single_answer ds edge scope (court_needed ds base) money
  exact fun h u ok => ⟨_,h u ok⟩

theorem common105 (facts : consistentFacts C (fun _ => [])) :
    JointlyRealizable (simultaneous105 C L H T) ↔ missingAgreement S := by
  rw [filings_exact _ _ facts,baseline_iff _ _ facts,archive_baseline]

end Obligations.Audit.BookFill.Universal
