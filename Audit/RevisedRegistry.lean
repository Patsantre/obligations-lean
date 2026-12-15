import Audit.RevisedAudit

namespace Obligations.Audit.RevisedBalances
open Consistency Composition SettlementPaths SettlementSeries SettlementReview
open SettlementBook (allowed exactLedger)
open BalanceHistory (BasisWitness Transition)
open PaymentKnowledge (Archive paid extra later inside)
open Surety (Moment)
variable {I : Type} [DecidableEq I]
variable (old : List Receipt) (xs : Archive I) (rs : I → Date → BasisRecord)
  (choose : Policy I) (a : Date)

open PaymentKnowledgeRegistry (registry assessment net exists_rows)

def amounts (s : Date) (i : I) := debt rs choose i s

abbrev Reports := (s : Date) → RegistryIdentity.Result
  (PaymentKnowledgeRegistry.refs (id : I → I) (fun _ => s))
  (PaymentKnowledgeRegistry.book (amounts rs choose s) id (fun _ => s))

def registryParts (s : Date) : Family.Part Unit Unit (Reports rs choose) :=
  { Family.part (registry (amounts rs choose s) id (fun _ => s))
      (⟨fun _ => xs,id⟩ : Projection Unit Unit (Archive I) Unit) (fun r => r s) with
    applies := fun t => inside t s }

def review := Family.model (registryParts xs rs choose)
  (ready old xs rs) (fun _ _ => True)

def combined := Composition.model (model old xs rs choose) (review old xs rs choose)
  Projection.identity Projection.identity
  (fun t out rows => ∀ s, inside t s → ∀ i, (rows s).1 i = (out i s).1 .closing)

theorem lift (out : Outputs xs rs choose) (w : Witness (model old xs rs choose) a out) :
    ∃ reports, Witness (combined old xs rs choose) a (out,reports) := by
  have one (s : Date) : ∃ rep : RegistryIdentity.Result
      (PaymentKnowledgeRegistry.refs (id : I → I) (fun _ => s))
      (PaymentKnowledgeRegistry.book (amounts rs choose s) id (fun _ => s)),
      inside a s → Witness (registry (amounts rs choose s) id (fun _ => s)) (assessment xs a) rep ∧
        ∀ i, rep.1 i = (out i s).1 .closing := by
    by_cases h : inside a s
    · obtain ⟨answers,ok⟩ := exists_rows xs (amounts rs choose s) id (fun _ => s) a (fun _ => h)
      refine ⟨(_,answers),fun _ => ⟨ok,?_⟩⟩
      intro i
      rw [determined old xs rs choose a out w i s h]
      rfl
    exact ⟨(fun _ => none,fun _ => none),fun yes => False.elim (h yes)⟩
  let reports : Reports rs choose := fun s => (one s).choose
  exact ⟨reports,(Composition.witness_iff ..).mpr ⟨w,
    (Family.witness_iff ..).mpr ⟨trivial,fun s h => ((one s).choose_spec h).1⟩,
    fun s h => ((one s).choose_spec h).2⟩⟩

theorem combined_iff :
    (∃ o, Witness (combined old xs rs choose) a o) ↔
      ∃ out, Witness (model old xs rs choose) a out := by
  constructor
  · rintro ⟨⟨out,_⟩,w⟩
    exact ⟨out,((Composition.witness_iff ..).mp w).1⟩
  rintro ⟨out,w⟩
  obtain ⟨cert,both⟩ := lift old xs rs choose a out w
  exact ⟨(out,cert),both⟩

theorem simultaneous (high : I → Bool) :
    JointlyRealizable (combined old xs rs (fun i => endpoint (high i))) := by
  intro t h
  exact (combined_iff ..).mpr (joint old xs rs high t h.1)

end Obligations.Audit.RevisedBalances
