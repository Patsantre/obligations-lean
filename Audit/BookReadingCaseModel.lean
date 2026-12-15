import Audit.BookCurveTests
namespace Obligations.Audit.BookReadingCase
open BookSemantic BookBeneficiary BookFill Consistency
set_option maxRecDepth 8192
set_option maxHeartbeats 2000000
open Composition

abbrev Work := Block.values (workBlock String)
def amount (r : BookCoercion.Reading) : Nat := if r = .author then 0 else 9

def certified (a : Input) (x : Allocation) :=
  let z := a.history
  BookWitness.verified a.reading z.part z.objected z.intact z.yes z.seq x.delta

def legal (a : Input) (x : Allocation) (w : Work) :=
  feasible a x ∧ certified a x ∧ BookCoercion.checkedWork a.reading w

theorem lift (a : Input) (x : Allocation) (ok : realizes a x) :
    ∃ w, legal a x w ∧ w .court = amount a.reading := by
  obtain ⟨l,u⟩ := (BookCoercion.verified_exact ..).mp ok.1.1
  let z := a.history
  obtain ⟨_,ans,_,_,money,_⟩ := BookCoercion.checked_balances a.reading z.part z.objected
    z.intact z.yes z.seq x.delta l u
  exact ⟨_,⟨ok.1,BookWitness.perReading _ _ _ _ _ _ _ l u,money⟩,money.1⟩

def combined : Model Facts BookCoercion.Reading (Option Rule) (Option Claim) Int (Allocation × Work) where
  admissible := model.admissible
  possible a o := legal a o.1 o.2
  derives a r c v := match r,c with
    | some rule,some k => applicable a rule k v
    | none,none => v = amount a.reading
    | _,_ => False
  satisfies o c v := match c with
    | some k => value o.1 k = v
    | none => Int.ofNat (o.2 .court) = v
  gap a c := match c with
    | some k => model.gap a k
    | none => False

theorem lift_witness (a : Input) (x : Allocation) (h : realizes a x) :
    ∃ w, Witness combined a (x,w) := by
  obtain ⟨w,g,e⟩ := lift a x h
  refine ⟨w,g,?_⟩
  intro r c v rule
  cases r <;> cases c
  · exact (congrArg Int.ofNat e).trans (Eq.symm rule)
  · exact False.elim rule
  · exact False.elim rule
  · exact h.2 _ _ _ rule

theorem project (a : Input) (x : Allocation) (w : Work) (h : Witness combined a (x,w)) :
    realizes a x ∧ w .court = amount a.reading :=
  ⟨⟨h.1.1,fun r c v e => h.2 (some r) (some c) v e⟩,h.1.2.2.1⟩

theorem joint105 : JointlyRealizable combined := by
  intro a ha
  obtain ⟨w,h⟩ := lift_witness a _ (realization a (valid _ ha.2.2))
  exact ⟨_,h⟩

theorem compatible105 : Compatible combined := joint_implies_compatible _ joint105

end Obligations.Audit.BookReadingCase
