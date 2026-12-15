import Audit.BookSalesAnswers
namespace Obligations.Audit.BookFill.Sales
open Consistency Composition BookReadings BookChronology Identity
open Surety
variable {Id P I : Type} [DecidableEq Id] [DecidableEq P] {r : Profile}

open Events Origin
variable (rows : List (Notice Id)) (ds : I → Identity.Case Id P sarbash)
variable (batch : ∀ i, Batch (ds i) rows)

def detailed (i : I) := build (batch i)

theorem lift_base (tie : I → I → Topic → Prop) (original : baseline ds tie) :
    baseline (detailed rows ds batch) tie := by
  obtain ⟨y,run,agree⟩ := original
  have move (i) := carry (batch i) (y i) (run i)
  let z := fun i => Classical.choose (move i)
  have spec (i) := Classical.choose_spec (move i)
  refine ⟨z,fun i => (spec i).1,?_⟩
  rintro i j k ⟨edge,same⟩
  unfold detailed at same
  rw [same_question,same_question] at same
  apply (triple_eq ..).mp
  exact ((spec i).2 _).trans (((triple_eq ..).mpr (agree i j k ⟨edge,same⟩)).trans
    ((spec j).2 _).symm)

theorem lift_facts (j : Journal Id P) (read : ∀ i, recorded j (ds i)) :
    consistentFacts (detailed rows ds batch) (fun _ => []) := by
  refine ⟨(facts j ds read).1,?_⟩
  intro i k hit
  have same : sameSnapshot (ds i) (ds k) := hit
  have debt : debtOf (ds i).p = debtOf (ds k).p := Prod.ext same.1.1 same.1.2
  have old := (read i).2
  rw [debt,same.2.1,same.2.2,(read k).2] at old
  have pay := (Prod.mk.inj (Option.some.inj old).symm).1
  have run := (batch i).post
  rw [pay,(batch k).post] at run
  have base := (Except.ok.inj run).symm
  have pool := (batch i).start
  rw [pay,base,(batch k).start] at pool
  have lots := (batch i).read
  rw [pay,same.2.1,same.2.2,(batch k).read] at lots
  refine ⟨?_,congrArg (·.demand) pay,congrArg (·.imputation) pay,rfl⟩
  change (actual (batch i)).file = (actual (batch k)).file
  unfold actual
  rw [base,← pool,← Option.some.inj lots]

end Obligations.Audit.BookFill.Sales
