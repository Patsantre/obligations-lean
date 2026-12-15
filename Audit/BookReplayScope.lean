import Audit.BookReplayDocket
namespace Obligations.Audit.BookFill.Identity
open Consistency Composition Paragraphs ParagraphSources RegistryIdentity BookReadings BookChronology
open BookSuretyPayment
variable {Id Party I : Type} [DecidableEq Id] [DecidableEq Party] {r : Profile}
variable (cases : I → Case Id Party r)
local notation "P" => fun i => planOf (cases i)
local notation "Base" => unified cases (links cases) (consistentFacts cases)
variable (tie : I → I → Topic → Prop)

def related (i j : I) (q : Paragraph) :=
  ∀ k, q = topic k → tie i j k

def together105 :=
  { Base with possible := fun a y => (Base).possible a y ∧
      (∀ i j q, related tie i j q →
        query (cases i) (a.history i) q = query (cases j) (a.history j) q →
        reply (cases i) (y i) q = reply (cases j) (y j) q) }

def linkedTopic (i j : I) (k : Topic) :=
  tie i j k ∧ query (cases i) [] (topic k) = query (cases j) [] (topic k)

def baseline :=
  ∃ y : Portfolio.Answers P, (∀ i, runAt (cases i) [] (y i)) ∧
    ∀ i j k, linkedTopic cases tie i j k → triple (cases i) (y i) k = triple (cases j) (y j) k

theorem from_baseline (base : baseline cases tie) : JointlyRealizable (together105 cases tie) := by
  obtain ⟨y,ok,shared⟩ := base
  intro a valid
  have move (i) := replay (cases i) (a.history i) (y i) (ok i)
  let z := fun i => Classical.choose (move i)
  have spec (i) := Classical.choose_spec (move i)
  have ledger (x : Portfolio.Address I) :
      Portfolio.field P z x = some (Portfolio.lower P a.history x) := (spec x.1).2.1 x.2
  have joint : Witness (Portfolio.combined P (links cases) (consistentFacts cases)) a z := by
    apply (Portfolio.witness_iff ..).mpr
    refine ⟨?_,fun i => (spec i).1.1⟩
    intro x t edge
    rw [ledger,ledger,shared_lower cases a.history valid.2 x t edge]
  have w : Witness Base a z := ⟨⟨joint.1,fun i => (spec i).1.2⟩,joint.2⟩
  refine ⟨z,⟨w.1,?_⟩,w.2⟩
  intro i j q connected eq
  rcases split_rows q with fix | rfl | ⟨k,rfl⟩
  · exact identical_answers _ _ _ w i j q q fix eq
  · rw [suit_reply _ _ _ (spec i).1.1,suit_reply _ _ _ (spec j).1.1,
      (spec i).2.1,(spec j).2.1,same_lower _ _ _ _ eq]
  have off := distinct_suit k
  rw [query_stable _ _ _ off,query_stable (cases j) _ _ off] at eq
  rw [(spec i).2.2 _ off,(spec j).2.2 _ off]
  exact (triple_eq ..).mpr (shared i j k ⟨connected _ rfl,eq⟩)

theorem baseline_iff (compatible : consistentFacts cases (fun _ => [])) :
    JointlyRealizable (together105 cases tie) ↔ baseline cases tie := by
  refine ⟨?_,from_baseline cases tie⟩
  intro joint
  let a : Assessment (I → Lawsuits Id Party) Profile := ⟨fun _ => [],⟨0,0⟩,⟨0,0⟩,r⟩
  obtain ⟨y,⟨⟨ok,reg⟩,same⟩,sat⟩ := joint a ⟨rfl,compatible⟩
  have w : Witness (Portfolio.combined P (links cases) (consistentFacts cases)) a y := ⟨ok,sat⟩
  have all := ((Portfolio.witness_iff ..).mp w).2
  refine ⟨y,fun i => ⟨all i,reg i⟩,?_⟩
  rintro i j k ⟨link,eq⟩
  apply (triple_eq ..).mp
  apply same i j _ _ eq
  intro t sameTopic
  have e : k = t := by cases k <;> cases t <;> first | rfl | cases sameTopic
  exact e ▸ link

end Obligations.Audit.BookFill.Identity
