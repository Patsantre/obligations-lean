import Audit.BookOverlapModel
namespace Obligations.Audit.BookFill.Identity
open Consistency Composition Paragraphs ParagraphSources RegistryIdentity BookReadings BookChronology
open BookSuretyPayment
variable {Id Party I : Type} [DecidableEq Id] [DecidableEq Party] {r : Profile}
variable (cases : I → Case Id Party r)
local notation "P" => fun i => planOf (cases i)
variable (edge : Portfolio.Links I) (scope : (I → Lawsuits Id Party) → Prop)
local notation "Base" => unified cases edge scope
variable (tie : I → I → Topic → Prop)

private theorem amount_inj (x y : Option Nat)
    (eq : (⟨paragraph .suit,PUnit.unit,x⟩ : Reply) = ⟨paragraph .suit,PUnit.unit,y⟩) : x = y := by
  injection eq with _ h
  injection h

theorem extract_across (joint : JointlyRealizable (across105 cases edge scope tie))
    (h : I → Lawsuits Id Party) (inScope : scope h) :
    baseline cases tie ∧ Portfolio.consistent P (augmented cases edge h) h := by
  let a : Assessment (I → Lawsuits Id Party) Profile := ⟨h,⟨0,0⟩,⟨0,0⟩,r⟩
  obtain ⟨y,⟨⟨ok,reg⟩,same⟩,sat⟩ := joint a ⟨rfl,inScope⟩
  have w : Witness (Portfolio.combined P edge scope) a y := ⟨ok,sat⟩
  obtain ⟨agree,all⟩ := (Portfolio.witness_iff ..).mp w
  constructor
  · have move (i) := transfer (cases i) (h i) [] ((planOf (cases i)).low [])
      (fun k => ⟨Nat.le_refl _,limits (cases i) [] k⟩) (y i) ⟨all i,reg i⟩
    let z := fun i => Classical.choose (move i)
    have spec (i) := Classical.choose_spec (move i)
    refine ⟨z,fun i => (spec i).1,?_⟩
    rintro i j k ⟨link,eq⟩
    apply (triple_eq ..).mp
    have off := distinct_suit k
    rw [(spec i).2.2 _ off,(spec j).2.2 _ off]
    apply same i j
    · intro t sameTopic
      have e : k = t := by cases k <;> cases t <;> first | rfl | cases sameTopic
      exact e ▸ link
    rw [query_stable _ _ _ off,query_stable (cases j) _ _ off]
    exact eq
  apply (Portfolio.simultaneous ..).mp
  refine ⟨y,?_,all⟩
  rintro ⟨i,k⟩ ⟨j,l⟩ hit
  rcases hit with direct | ⟨hk,hl,eq⟩
  · exact agree _ _ direct
  change k = _ at hk
  change l = _ at hl
  subst k
  subst l
  have ans := same i j (paragraph .suit) (fun t bad => False.elim (distinct_suit t bad.symm)) eq
  rw [suit_reply _ _ _ (all i),suit_reply _ _ _ (all j)] at ans
  exact amount_inj _ _ ans

theorem across_exact (live : ∃ h, scope h) :
    JointlyRealizable (across105 cases edge scope tie) ↔
      baseline cases tie ∧ compatibleRanges cases edge scope := by
  obtain ⟨h,ok⟩ := live
  exact ⟨fun joint => ⟨(extract_across cases edge scope tie joint h ok).1,
    fun xs hx => (extract_across cases edge scope tie joint xs hx).2⟩,
    fun x => assemble_across cases edge scope tie x.2 x.1⟩

end Obligations.Audit.BookFill.Identity
