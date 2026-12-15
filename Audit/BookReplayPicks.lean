import Audit.BookReplayMenu
namespace Obligations.Audit.BookFill.Identity
open Consistency Composition Paragraphs ParagraphSources RegistryIdentity BookReadings BookChronology
open BookSuretyPayment
variable {Id Party I : Type} [DecidableEq Id] [DecidableEq Party] {r : Profile}
variable (cases : I → Case Id Party r)
local notation "P" => fun i => planOf (cases i)
local notation "Base" => unified cases (links cases) (consistentFacts cases)
variable (tie : I → I → Topic → Prop)

def compatiblePicks (x : I → Picks) :=
  (∀ i, x i ∈ menu (cases i)) ∧ ∀ i j k, linkedTopic cases tie i j k → x i k = x j k

theorem picks_iff : baseline cases tie ↔ ∃ x, compatiblePicks cases tie x := by
  constructor
  · rintro ⟨y,ok,shared⟩
    have choices (i) := covered (cases i) (y i) (ok i)
    let x := fun i => Classical.choose (choices i)
    have hit (i k) : triple (cases i) (y i) k = some (x i k) := (Classical.choose_spec (choices i)).2 k
    exact ⟨x,fun i => (menu_exact ..).mpr ⟨_,ok i,hit i⟩,fun i j k same =>
      Option.some.inj ((hit i k).symm.trans ((shared i j k same).trans (hit j k)))⟩
  rintro ⟨x,mem,agree⟩
  have one (i) := (menu_exact ..).mp (mem i)
  let y := fun i => Classical.choose (one i)
  have spec (i) := Classical.choose_spec (one i)
  refine ⟨y,fun i => (spec i).1,?_⟩
  intro i j k same
  exact ((spec i).2 k).trans ((congrArg some (agree i j k same)).trans ((spec j).2 k).symm)

theorem choices_exact (compatible : consistentFacts cases (fun _ => [])) :
    JointlyRealizable (together105 cases tie) ↔ ∃ x, compatiblePicks cases tie x :=
  (baseline_iff cases tie compatible).trans (picks_iff cases tie)

theorem unconstrained :
    JointlyRealizable (together105 cases (fun _ _ _ => False)) := by
  apply from_baseline
  apply (picks_iff ..).mpr
  exact ⟨fun i => Classical.choose (nonempty_menu (cases i)),
    fun i => Classical.choose_spec (nonempty_menu (cases i)),fun _ _ _ h => False.elim h.1⟩

end Obligations.Audit.BookFill.Identity
