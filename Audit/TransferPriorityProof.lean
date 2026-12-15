import Audit.TransferPriority
import Audit.TransferRisk

namespace Obligations.Audit.TransferPriority
open ClaimTransfer Priority FormationTransfer TransferDelta
open Surety (Moment)
variable {P : Type} [DecidableEq P]

theorem inspect_iff (c : Contest P) (t : Moment) :
    inspectAt c t = true ↔ resolved c t := by
  simp only [inspectAt,resolved,some_iff,ok_iff]
  apply exists_congr
  intro s
  apply and_congr_right
  intro _
  apply exists_congr
  intro o
  apply and_congr_right
  intro _
  have empty (l : List (Title P)) : l.isEmpty = true ↔ l = [] := by cases l <;> simp [List.isEmpty]
  cases h : o.first with
  | none =>
    simp only [testOrder,h,Bool.and_eq_true,empty,Bool.not_eq_true,decide_eq_true_eq,
      ok_iff,and_assoc]
    constructor
    · rintro ⟨le,k,holder,ws,e,bs,y,rfl⟩
      exact ⟨le,by simpa using k,holder,ws,e,y⟩
    rintro ⟨le,k,holder,ws,e,y⟩
    exact ⟨le,by simp [k],holder,ws,e,ws,y,rfl⟩
  | some g =>
    simp only [testOrder,h,Bool.and_eq_true,earlier_iff,ok_iff,some_iff,decide_eq_true_eq,matches_iff]
    apply and_congr_right
    intro _
    constructor
    · rintro ⟨_,ad,a,rfl,ws,e,_,pos,p,rfl,rfl,ok⟩
      exact ⟨a,p,ad,e,pos,ok⟩
    rintro ⟨a,p,ad,e,pos,ok⟩
    exact ⟨_,ad,a,rfl,_,e,_,pos,p,rfl,rfl,ok⟩

theorem singleHolder (c : Contest P) (t : Moment) (h : resolved c t)
    (g : Title P) (gs : List (Title P))
    (title : (race c).atTime t t = .ok ⟨some g,gs⟩)
    (n : Nat) (s : Split P) (a : agrees c.bundle.link.origin c.bundle.link.terms t n s) :
    leads g gs ∧ s.holder = g.recipient ∧ s.share = n ∧ s.retained = 0 ∧ n ≤ g.units ∧
    ∃ p, (race c).positionAt t t c.evidence = .ok (some p) ∧
      p.assigned = n ∧ p.original = 0 ∧ p.elsewhere = 0 ∧ p.discharged + n = c.bundle.link.origin.principal := by
  obtain ⟨z,readZ,o,order,res⟩ := h
  have eq := Option.some.inj (readZ.symm.trans a.1)
  subst z
  have ord := Except.ok.inj (order.symm.trans title)
  subst o
  obtain ⟨lead,_,p,_,_,get,ok⟩ := res
  obtain ⟨_,_,_,holder,zero,le,_,_,_,_,_,_,_,old,other,share,used,_⟩ := ok
  have amount := a.2.1
  have total := a.2.2.1
  exact ⟨lead,holder,by omega,zero,by omega,p,get,by omega,old,other,by omega⟩

end Obligations.Audit.TransferPriority
