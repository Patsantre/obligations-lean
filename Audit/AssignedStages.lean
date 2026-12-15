import Audit.SetoffStages
import Audit.AssignedExecution

namespace Obligations.Audit.AssignedStages
open AssignedExecution Setoff
variable {P I : Type} [DecidableEq P] [DecidableEq I]
variable (a : AssignedBar.Input P I) (o : AssignedSetoff.Result P)

/-- Сужение объёма не заменяет ни одно из двух требований. На срезе
доставки все решения принимаются в один момент, хотя действие зачёта
по разным частям может относиться к разным более ранним датам. -/
def Matches (s : Stage P) :=
  s.notice.id = a.history.notice.id ∧ s.notice.recipient = o.holder ∧
  s.notice.active.target = a.history.notice.active.target ∧
  s.notice.passive.target = a.history.notice.passive.target ∧
  s.notice.delivered = some a.cut ∧ s.decision = a.cut ∧ a.cut.before s.effective = false

theorem replay (date : AssignedBar.delivered a) (valid : shared a o)
    (used : o.ledger.entries ≠ []) (d : Discharge.Duty String P) (snap : restored a d) :
    ∃ n plan, narrowed a.history.notice n ∧ plan ≠ [] ∧ Chronological plan ∧
      (∀ s ∈ plan, s.notice = n ∧ Matches a o s) ∧ ReplayedInOrder (book a d) [n] a.cut plan o.ledger := by
  obtain ⟨_,e,other,_,idle | actual⟩ := valid
  · exact False.elim (used idle.1)
  cases same_duty a snap other
  obtain ⟨addr,n,choice,run,_⟩ := actual
  have post : postAssigned (book a d) n o.holder a.knownThrough = .ok o.ledger := run
  rw [date.2] at post
  obtain ⟨plan,chron,ok,history⟩ := SetoffStages.assigned n a.cut _ _ _ post
  refine ⟨n,plan,choice,SetoffStages.nonempty _ _ history used,chron,?_,history⟩
  intro s m
  obtain ⟨id,recipient,_,delivered,active,passive,_⟩ := same_notice _ _ choice
  have stamp := delivered.trans date.1
  have decision := SetoffStages.sameDay _ _ plan ok stamp s m
  obtain ⟨eq,before,_⟩ := ok s m
  refine ⟨eq,?_⟩
  unfold Matches
  rw [eq]
  exact ⟨id,recipient.trans addr,active,passive,stamp,decision,before⟩

end Obligations.Audit.AssignedStages
