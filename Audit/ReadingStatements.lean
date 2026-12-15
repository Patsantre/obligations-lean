import Audit.StatementComplete

namespace Obligations.Audit.ReadingStatements
open AssignedExecution AssignedSlices AssignedSetoff
variable {P I : Type} [DecidableEq P] [DecidableEq I]
variable (a : AssignedBar.Input P I) (o : Result P) (mode : AssignedBar.Mode) (q : Result P)
variable (date : AssignedBar.delivered a) (one : AssignedBar.produced a o)
variable (two : AssignedBar.produced {a with reading := mode} q)

theorem initial : o.holder = q.holder ∧ o.retained = q.retained ∧ o.holderBefore = q.holderBefore := by
  obtain ⟨t,state,arrival,observed,_,_,_,_,holder,kept,before⟩ :=
    assessed_on a.history.price a.history.other a.history.basis a.history.notice a.reading.1
      a.history.awareness a.reading.2 o one
  obtain ⟨s,other,arrived,actual,_,_,_,_,who,left,prior⟩ :=
    assessed_on a.history.price a.history.other a.history.basis a.history.notice mode.1
      a.history.awareness mode.2 q two
  cases Option.some.inj (arrival.symm.trans arrived)
  cases Except.ok.inj (observed.symm.trans actual)
  exact ⟨holder.trans who.symm,kept.trans left.symm,before.trans prior.symm⟩

def Compare (x y : Statement) :=
  x.range = y.range ∧ x.before = y.before ∧ x.retained = y.retained ∧
  x.holder + o.applied = y.holder + q.applied ∧ x.total + o.applied = y.total + q.applied ∧
  (x = y ↔ o.applied = q.applied) ∧ (x.total < y.total ↔ q.applied < o.applied)

/-- Сопоставление на одних фактах, в том числе при разных прочтениях
досрочного зачёта. Вывод касается остатков, а не тождества всех проводок. -/
theorem compare (x y : Statement) (left : AssignedSlices.read a o = .ok x)
    (right : AssignedSlices.read {a with reading := mode} q = .ok y) : Compare o q x y := by
  let b := {a with reading := mode}
  have date' : AssignedBar.delivered b := date
  obtain ⟨⟨g,d,snap,part⟩,_⟩ := AssignedSlices.statement a o date
    ((AssignedExecution.exact a o date).mpr one) x left
  obtain ⟨⟨g',d',snap',part'⟩,_⟩ := AssignedSlices.statement b q date'
    ((AssignedExecution.exact b q date').mpr two) y right
  have eq := Except.ok.inj (snap.symm.trans snap')
  cases eq
  have span : x.range = y.range := part.trans part'.symm
  obtain ⟨_,retained,prior⟩ := initial a o mode q one two
  obtain ⟨z,h,k,t⟩ := StatementExact.statement a o date one x left
  obtain ⟨z',h',k',t'⟩ := StatementExact.statement b q date' two y right
  have sum := sharesAfterSetoff o
  have sum' := sharesAfterSetoff q
  refine ⟨span,by omega,by omega,by omega,by omega,?_,by omega⟩
  constructor
  · intro same
    subst y
    omega
  intro same
  cases x
  cases y
  simp only [Statement.mk.injEq]
  simp only at span z h k t z' h' k' t'
  exact ⟨span,by omega,by omega,by omega,by omega⟩

theorem reports :
    ∃ x y, AssignedSlices.read a o = .ok x ∧ AssignedSlices.read {a with reading := mode} q = .ok y ∧
      Compare o q x y := by
  obtain ⟨x,left⟩ := StatementComplete.available a o date one
  obtain ⟨y,right⟩ := StatementComplete.available {a with reading := mode} q date two
  exact ⟨x,y,left,right,compare a o mode q date one two x y left right⟩

end Obligations.Audit.ReadingStatements
