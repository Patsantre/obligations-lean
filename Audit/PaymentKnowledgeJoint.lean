import Audit.PaymentKnowledgeLink

namespace Obligations.Audit.PaymentKnowledgeRegistry
open Consistency Composition RegistryIdentity RegistryEvidence PaymentKnowledge
open SettlementPaths SettlementSeries LocalVariants Paragraphs
variable {I J : Type} [DecidableEq I] [DecidableEq J]
  (xs : Archive I) (n : I → Option Nat) (who : J → I) (whenAt : J → Date)
  (a : Date)

variable (old : List Receipt) (rs : I → SettlementReview.Record)

def combined := Composition.model (history old xs rs n) (registry n who whenAt)
  Projection.identity (⟨fun _ => xs,id⟩ : Projection Unit Unit (Archive I) Unit)
  (fun _ left right => ∀ j, right.1 j = (left (who j) (whenAt j)).1 .closing)

theorem lift (past : ∀ j, inside a (whenAt j)) (out : Outputs xs rs n)
    (w : Witness (history old xs rs n) a out) :
    ∃ cert, Witness (combined xs n who whenAt old rs) a (out,cert) := by
  obtain ⟨answers,ok⟩ := linked xs n who whenAt a past old rs out w
  exact ⟨(_,answers),(Composition.witness_iff ..).mpr ⟨w,ok,fun _ => rfl⟩⟩

theorem admissible :
    (combined xs n who whenAt old rs).admissible a ↔
      PaymentKnowledge.ready old xs rs a ∧ ∀ j, inside a (whenAt j) := by
  constructor
  · exact fun h => ⟨h.1,h.2.1⟩
  rintro ⟨ok,past⟩
  exact ⟨ok,past,ok.1,ok.2.1.1,fun _ _ _ m => False.elim (List.not_mem_nil _ m)⟩

theorem simultaneous (base : ∀ i, SettlementPaths.Valid (SettlementReview.basis (rs i)) a) :
    ∃ choice : I → Option Nat, (∀ i, choice i = none ↔ SettlementReview.missing (rs i) = true) ∧
      ∀ prior docs, JointlyRealizable (combined docs choice who whenAt prior rs) := by
  obtain ⟨choice,gap,all⟩ := PaymentKnowledge.joint rs a base
  refine ⟨choice,gap,?_⟩
  intro prior docs t ok
  obtain ⟨out,w⟩ := all prior docs t ok.1
  obtain ⟨cert,h⟩ := lift docs choice who whenAt t prior rs ok.2.1 out w
  exact ⟨(out,cert),h⟩

def check (claims : List I) (ids : List J) :=
  PaymentKnowledge.check old xs rs n a claims && ids.all fun j =>
    !a.cut.before (whenAt j).cut && !a.knownThrough.before (whenAt j).knownThrough &&
      !(whenAt j).knownThrough.before (whenAt j).cut

theorem check_iff (claims : List I) (ids : List J) (roster : ∀ i, i ∈ claims)
    (cover : ∀ j, j ∈ ids) :
    check xs n whenAt a old rs claims ids = true ↔
      (combined xs n who whenAt old rs).admissible a ∧
      ∃ out, Witness (combined xs n who whenAt old rs) a out := by
  rw [check,Bool.and_eq_true,PaymentKnowledge.check_iff _ _ _ _ _ _ roster,
    admissible,List.all_eq_true]
  simp only [Bool.and_eq_true,Bool.not_eq_true',cover,forall_const]
  constructor
  · rintro ⟨⟨ok,out,w⟩,past⟩
    obtain ⟨cert,both⟩ := lift xs n who whenAt a old rs past out w
    exact ⟨⟨ok,past⟩,(out,cert),both⟩
  rintro ⟨⟨ok,past⟩,⟨out,cert⟩,both⟩
  exact ⟨⟨ok,out,((Composition.witness_iff ..).mp both).1⟩,past⟩

end Obligations.Audit.PaymentKnowledgeRegistry
