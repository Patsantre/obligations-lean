import Audit.ChoiceConsistency
import Audit.JointComposition
namespace Obligations.Audit.BookRemedies
open ChoiceOfPerformance Consistency Composition

/- С. 29–31. Указано одно основание полномочия либо действует
исходное правило о выборе должника. Коллизия оснований сюда не входит. -/
inductive Authority where
  | statute | otherAct | contract
  deriving DecidableEq

def holder (grant : Option (Authority × Holder)) := (grant.map Prod.snd).getD .debtor

structure Notice (P : Type) where
  actor : Holder
  item : P
  delivered : Bool

variable {P : Type} (a : Alternative P) [DecidablePred a.available]

def eligible (n : Notice P) : Prop :=
  n.delivered = true ∧ n.actor = a.holder ∧ a.available n.item

instance (n : Notice P) : Decidable (eligible a n) := by unfold eligible; infer_instance

def first : List (Notice P) → Option P
  | [] => none
  | n :: ns => if eligible a n then some n.item else first ns

theorem absent (ns : List (Notice P)) :
    first a ns = none ↔ ∀ n ∈ ns, ¬ eligible a n := by
  induction ns with
  | nil => simp [first]
  | cons n ns ih => by_cases h : eligible a n <;> simp [first,h,ih]

def prefer : Option P → Option P → Option P
  | none, y => y
  | some p, _ => some p

theorem append (ns rest : List (Notice P)) :
    first a (ns ++ rest) = prefer (first a ns) (first a rest) := by
  induction ns with
  | nil => rfl
  | cons n ns ih => by_cases h : eligible a n <;> simp [first,h,ih,prefer]

theorem binding (ns rest : List (Notice P)) (p : P) (h : first a ns = some p) :
    first a (ns ++ rest) = some p := by
  rw [append,h]; rfl

theorem first_exact (ns : List (Notice P)) (p : P) :
    first a ns = some p ↔ ∃ pre n post, ns = pre ++ n :: post ∧
      (∀ m ∈ pre, ¬ eligible a m) ∧ n.delivered = true ∧ n.item = p ∧
      Fixes a .awaitingChoice (.choiceBy n.actor) (.fixed p) := by
  constructor
  · induction ns with
    | nil => simp [first]
    | cons n ns ih =>
      intro e
      by_cases good : eligible a n
      · rw [first,if_pos good] at e
        cases e
        exact ⟨[],n,ns,rfl,by simp,good.1,rfl,(timelyChoice_iff ..).mpr good.2⟩
      rw [first,if_neg good] at e
      obtain ⟨pre,m,post,rfl,early,h⟩ := ih e
      exact ⟨n::pre,m,post,rfl,by simp only [List.forall_mem_cons]; exact ⟨good,early⟩,h⟩
  rintro ⟨pre,n,post,rfl,early,del,rfl,fix⟩
  rw [append,(absent _ _).mpr early,first,if_pos (show eligible a n from
    ⟨del,(timelyChoice_iff ..).mp fix⟩)]
  rfl

def declaration (stage : ChoiceStage P) (who : Initiative) (p : P) :
    Assessment (ChoiceConsistency.Declaration P) Unit :=
  ⟨⟨a,stage,who,p⟩,⟨0,0⟩,⟨0,0⟩,()⟩

theorem registry (ns : List (Notice P)) (p : P) (h : first a ns = some p) :
    a.available p ∧
    Witness (ChoiceConsistency.alternative P) (declaration a .awaitingChoice (.choiceBy a.holder) p) (some p) ∧
    ∀ who q, Witness (ChoiceConsistency.alternative P) (declaration a (.fixed p) who q) (some p) := by
  obtain ⟨_,n,_,_,_,_,_,fix⟩ := (first_exact a ns p).mp h
  have good := ((timelyChoice_iff ..).mp fix).2
  obtain ⟨x,hx⟩ := ChoiceConsistency.alternative_realizable P
    (declaration a .awaitingChoice (.choiceBy a.holder) p) rfl
  have ex := hx.2 true () (some p) ⟨.inTime good,rfl⟩
  change x = some p at ex
  refine ⟨good,ex ▸ hx,?_⟩
  intro who q
  obtain ⟨y,hy⟩ := ChoiceConsistency.alternative_realizable P (declaration a (.fixed p) who q) rfl
  have ey := hy.2 false () (some p) ⟨(fixedMeansNoFurtherChoice fix who (.fixed q)).1,rfl⟩
  change y = some p at ey
  exact ey ▸ hy

end Obligations.Audit.BookRemedies
