import Audit.BookChoiceGroupsArchive
import Audit.BookChoiceGroupsOrders
import Audit.BookRemedyRegisterDecision
namespace Obligations.Audit.BookChoiceGroups
open BookRemedies ChoiceOfPerformance
open PersonalLiquidationConsistency (Sequence)
open BookRemedyRegister (base accountCorrect)
set_option maxHeartbeats 3500000
variable (part objected intact yes : Bool) (seq : Sequence) (delta : Int)
variable (f : File) (g : Option Pick) (a : Account) (m : Menu) (ns : Mail) (gs : Grants)
def feasible := ∃ p ∈ persons gs, ∃ ys, Reorder ns ys ∧
  archive ⟨m,p,ys⟩ part objected intact yes seq delta f g a
def stable := ∀ p ∈ persons gs, ∀ ys, Reorder ns ys →
  archive ⟨m,p,ys⟩ part objected intact yes seq delta f g a
def authorized := ∃ p, satisfies gs p ∧ ∃ ys, Reorder ns ys ∧
  archive ⟨m,p,ys⟩ part objected intact yes seq delta f g a

def possible := base delta f a && (outcomes m ns gs).any (fun item => item == g)
def uniform := base delta f a && (outcomes m ns gs).all (fun item => item == g)
def strict := (resolve gs).isSome && possible delta f g a m ns gs

theorem some105 : possible delta f g a m ns gs = true ↔
    feasible part objected intact yes seq delta f g a m ns gs := by
  simp only [possible,base,Bool.and_eq_true,decide_eq_true_eq,accountCorrect,
    List.any_eq_true,beq_iff_eq,outcomeExact,feasible,exact105,selected]
  constructor
  · rintro ⟨⟨⟨b,c⟩,k⟩,_,⟨p,u,ys,r,e⟩,rfl⟩
    exact ⟨p,u,ys,r,b,e,c,k⟩
  rintro ⟨p,u,ys,r,b,e,c,k⟩
  exact ⟨⟨⟨b,c⟩,k⟩,g,⟨p,u,ys,r,e⟩,rfl⟩

theorem every105 : uniform delta f g a m ns gs = true ↔
    stable part objected intact yes seq delta f g a m ns gs := by
  simp only [uniform,base,Bool.and_eq_true,decide_eq_true_eq,accountCorrect,
    List.all_eq_true,beq_iff_eq,outcomeExact,stable,exact105,selected]
  constructor
  · rintro ⟨⟨⟨b,c⟩,k⟩,h⟩ p u ys r
    exact ⟨b,(h _ ⟨p,u,ys,r,rfl⟩).symm,c,k⟩
  intro h
  obtain ⟨p,u⟩ := nonempty gs
  obtain ⟨b,_,c,k⟩ := h p u ns (.keep _)
  refine ⟨⟨⟨b,c⟩,k⟩,?_⟩
  rintro _ ⟨q,v,ys,r,rfl⟩
  exact (h q v ys r).2.1.symm

theorem strict105 : strict delta f g a m ns gs = true ↔
    authorized part objected intact yes seq delta f g a m ns gs := by
  rw [strict,Bool.and_eq_true,some105 part objected intact yes seq]
  constructor
  · rintro ⟨ok,p,u,w⟩
    cases e : resolve gs with
    | none => simp [e] at ok
    | some q =>
      have sat := (resolveExact ..).mp e
      have eq := (agrees ..).mp sat p u
      exact ⟨p,eq ▸ sat,w⟩
  rintro ⟨p,sat,w⟩
  obtain ⟨q,u⟩ := nonempty gs
  have eq := (agrees ..).mp sat q u
  exact ⟨by rw [(resolveExact ..).mpr sat];rfl,p,eq.symm ▸ u,w⟩

theorem conflict105 (ok : base delta f a = true) :
    collision gs ↔ ¬ ∃ x, authorized part objected intact yes seq delta f x a m ns gs := by
  rw [conflict]
  apply not_congr
  constructor
  · rintro ⟨p,sat⟩
    simp only [base,Bool.and_eq_true,decide_eq_true_eq,accountCorrect] at ok
    exact ⟨_,p,sat,ns,.keep _,(exact105 ..).mpr ⟨ok.1.1,rfl,ok.1.2,ok.2⟩⟩
  exact fun ⟨_,p,sat,_⟩ => ⟨p,sat⟩

end Obligations.Audit.BookChoiceGroups
