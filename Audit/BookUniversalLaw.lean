import Audit.BookUniversalScope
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

local notation "M" => simultaneous105 C L H T

abbrev Solver (P : Type) [DecidableEq P] :=
  ∀ {a : Archive P} {r : Profile} (d : File a r), Lawsuits String P → (planOf (book d)).Result

def complete (solve : Solver P) :=
  ∀ {a : Archive P} {r : Profile} (d : File a r) (xs : Lawsuits String P),
    runAt (book d) xs (solve d xs) ∧
    ∀ q : Paragraph, Sales.Timed.accepted (query (book d) xs q) (reply (book d) (solve d xs) q)

def coherent (solve : Solver P) :=
  ∀ {a : Archive P} {r : Profile} {I : Type} (ds : I → File a r),
    let cs := collection ds
    let h := historiesFrom cs
    let m := simultaneous105 cs (links cs) h (ties (sources ds))
    consistentFacts cs (fun _ => []) →
      (missingAgreement (sources ds) ↔
        ∀ u, m.admissible u →
          Witness m u (fun k => solve (ds k.2) (localHistory h k)))

theorem answer_complete : complete (P := P) answerFor := by
  intro a r d xs
  have w := (answer_ok d xs).1
  exact ⟨w,answers _ _ _ w.1⟩

theorem answer_coherent : coherent (P := P) answerFor := by
  intro a r I batch
  dsimp only
  intro h
  exact (common105 batch h).symm.trans
    (uniform105 batch _ _ ⟨_,Events.empty _⟩ (lower_shared _ h))

theorem global_solution (P : Type) [DecidableEq P] :
    ∃ solve : Solver P, complete solve ∧ coherent solve :=
  ⟨answerFor,answer_complete,answer_coherent⟩

theorem uniform_witness (h : consistentFacts C (fun _ => [])) (penalty : missingAgreement S)
    (u : Assessment (Point H → Lawsuits String P) Profile) (ok : (M).admissible u) :
    Witness M u (restrict ds H) :=
  (answer_coherent ds h).mp penalty u ok

end Obligations.Audit.BookFill.Universal
