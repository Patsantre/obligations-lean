import Audit.BookIdentityView
namespace Obligations.Audit.BookFill.Identity
open Consistency Composition Paragraphs ParagraphSources RegistryIdentity BookReadings BookChronology
open BookSuretyPayment
variable {Id Party I : Type} [DecidableEq Id] [DecidableEq Party] {r : Profile}
variable (cases : I → Case Id Party r)
local notation "P" => fun i => planOf (cases i)
variable (edge : Portfolio.Links I) (scope : (I → Lawsuits Id Party) → Prop)
local notation "M" => Portfolio.combined P edge scope

def unified :=
  { M with possible := fun a y => (M).possible a y ∧
      ∀ i, regular (cases i) (a.history i) (y i) }

theorem unified_iff :
    JointlyRealizable (unified cases edge scope) ↔ JointlyRealizable M := by
  constructor
  · intro test a valid
    obtain ⟨y,⟨ok,_⟩,sat⟩ := test a valid
    exact ⟨y,ok,sat⟩
  intro test a valid
  obtain ⟨y,w⟩ := test a valid
  obtain ⟨agree,localW⟩ := (Portfolio.witness_iff P edge scope a y).mp w
  have item (i) := regularize (cases i) (a.history i) (y i) (localW i)
  let z := fun i => Classical.choose (item i)
  have spec (i) := Classical.choose_spec (item i)
  have eq (x) : Portfolio.field P z x = Portfolio.field P y x :=
    congrFun (congrArg read (spec x.1).2.1) x.2
  have ok : Witness M a z := by
    apply (Portfolio.witness_iff ..).mpr
    refine ⟨?_,fun i => (spec i).1⟩
    intro x t link
    rw [eq,eq,agree x t link]
  exact ⟨z,⟨ok.1,fun i => (spec i).2.2⟩,ok.2⟩

theorem unified_joint :
    JointlyRealizable (unified cases (links cases) (consistentFacts cases)) :=
  (unified_iff ..).mpr (shared_joint cases)

theorem identical_answers {a} {y} (w : Witness (unified cases edge scope) a y)
    (i j : I) (q t : Paragraph) (fixed : LocalVariants.fixed (leader q) = true)
    (eq : query (cases i) (a.history i) q = query (cases j) (a.history j) t) :
    reply (cases i) (y i) q = reply (cases j) (y j) t := by
  have e : leader q = leader t := congrArg Question.q eq
  rw [w.1.2 i q fixed,w.1.2 j t (e ▸ fixed),eq]

end Obligations.Audit.BookFill.Identity
