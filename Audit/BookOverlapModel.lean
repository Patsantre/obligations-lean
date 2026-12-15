import Audit.BookOverlapTransfer
namespace Obligations.Audit.BookFill.Identity
open Consistency Composition Paragraphs ParagraphSources RegistryIdentity BookReadings BookChronology
open BookSuretyPayment
variable {Id Party I : Type} [DecidableEq Id] [DecidableEq Party] {r : Profile}
variable (cases : I → Case Id Party r)
local notation "P" => fun i => planOf (cases i)
variable (edge : Portfolio.Links I) (scope : (I → Lawsuits Id Party) → Prop)
local notation "Base" => unified cases edge scope
variable (tie : I → I → Topic → Prop)
def across105 :=
  { Base with possible := fun a y => (Base).possible a y ∧
      (∀ i j q, related tie i j q →
        query (cases i) (a.history i) q = query (cases j) (a.history j) q →
        reply (cases i) (y i) q = reply (cases j) (y j) q) }

def augmented (h : I → Lawsuits Id Party) (x z : Portfolio.Address I) :=
  edge x z ∨ (x.2 = .surviving ∧ z.2 = .surviving ∧
    query (cases x.1) (h x.1) (paragraph .suit) = query (cases z.1) (h z.1) (paragraph .suit))

def compatibleRanges := ∀ h, scope h → Portfolio.consistent P (augmented cases edge h) h

theorem assemble_across (ranges : compatibleRanges cases edge scope) (base : baseline cases tie) : JointlyRealizable (across105 cases edge scope tie) := by
  obtain ⟨y,ok,shared⟩ := base
  intro a valid
  obtain ⟨pick,fit,same⟩ := (intervals_exact ..).mpr (ranges a.history valid.2)
  have move (i) := transfer (cases i) [] (a.history i) (fun k => pick (i,k)) (fun k => fit (i,k)) (y i) (ok i)
  let z := fun i => Classical.choose (move i)
  have spec (i) := Classical.choose_spec (move i)
  have ledger (x : Portfolio.Address I) :
      Portfolio.field P z x = some (pick x) := (spec x.1).2.1 x.2
  have joint : Witness (Portfolio.combined P edge scope) a z := by
    apply (Portfolio.witness_iff ..).mpr
    refine ⟨?_,fun i => (spec i).1.1⟩
    intro x t edge
    rw [ledger,ledger,same x t (.inl edge)]
  have w : Witness Base a z := ⟨⟨joint.1,fun i => (spec i).1.2⟩,joint.2⟩
  refine ⟨z,⟨w.1,?_⟩,w.2⟩
  intro i j q connected eq
  rcases split_rows q with fix | rfl | ⟨k,rfl⟩
  · exact identical_answers _ _ _ w i j q q fix eq
  · rw [suit_reply _ _ _ (spec i).1.1,suit_reply _ _ _ (spec j).1.1,
      (spec i).2.1,(spec j).2.1]
    dsimp only
    rw [same (i,.surviving) (j,.surviving) (.inr ⟨rfl,rfl,eq⟩)]
  have off := distinct_suit k
  rw [query_stable _ _ _ off,query_stable (cases j) _ _ off] at eq
  rw [(spec i).2.2 _ off,(spec j).2.2 _ off]
  exact (triple_eq ..).mpr (shared i j k ⟨connected _ rfl,eq⟩)

end Obligations.Audit.BookFill.Identity
