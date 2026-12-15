import Audit.BatchScheduleArchive
import Audit.BatchTiming

namespace Obligations.Audit.BatchCalendarDelay
open Consistency Composition Discharge Damages BatchCalendar BatchTimeline BatchPayments
open BatchIdentityFields BatchWires
open Surety (Moment)
variable {I P : Type} [DecidableEq P]

theorem opening (l : Setoff.Result P) (known : Moment) (q : BatchLiability.Query P)
    (v : BatchLiability.Output P) (valid : BatchLiability.answers l known q v) :
    (q.terms.incident.breachOn q.terms.ref.occurred.day).getD 0 ≠ 0 := by
  obtain ⟨_,h,⟨_,c,_,bound⟩,ok,_⟩ := valid
  have pos : (h.account.incident.breachOn h.account.ref.occurred.day).getD 0 ≠ 0 :=
    ok.2.2.2.2.2.2.1
  by_cases first : q.terms.ref = c.schedule.ref <;> cases second : q.terms.baseDuringDelay.isSome <;>
    simp [Delay.Case.bindAccount,first,second,bind,Except.bind,pure,Except.pure,throw,MonadExceptOf.throw] at bound
  rw [← bound] at pos
  rw [first]
  exact pos

variable (cal : CalendarBook P) (s : Archive P) (b : Ledger P) (ref : Ref String P)

theorem no_delay (valid : scheduled cal (Target.ofRef ref) b) (day : Nat)
    (early : day ≤ (window cal (Target.ofRef ref)).last) :
    (((BatchScheduleArchive.archive s b).terms ref).incident.breachOn day).getD 0 = 0 := by
  obtain ⟨d,h,_,due⟩ := valid
  rw [BatchScheduleArchive.opening _ _ _ d h]
  exact BatchCalendarBook.zero _ _ _ due day _ early

theorem after_deadline (valid : scheduled cal (Target.ofRef ref) b) (l : Setoff.Result P)
    (known cut : Moment) (v : BatchLiability.Output P)
    (ans : BatchLiability.answers l known (query (BatchScheduleArchive.archive s b) (ref,cut)) v) :
    (window cal (Target.ofRef ref)).last < ref.occurred.day := by
  have pos := opening _ _ _ _ ans
  change ((((BatchScheduleArchive.archive s b).terms ref).incident.breachOn
    ((BatchScheduleArchive.archive s b).terms ref).ref.occurred.day).getD 0) ≠ 0 at pos
  rw [(BatchScheduleArchive.archive s b).identifies] at pos
  exact Nat.lt_of_not_ge (fun early => pos (no_delay cal s b ref valid _ early))

theorem in_book (req : I → Request P) (cut : Moment) (es : List (Event P))
    (a : Assessment (BatchParagraphs.Input P) Unit) (rs : List Answer) (x : BatchSettlement.Base I P)
    (w : Witness (BatchChronology.model (BatchScheduleArchive.archive s (updateBook a.history.1 es rs))
      req cut es) a (rs,x)) (i : I) (valid : scheduled cal (Target.ofRef (req i).1) a.history.1) :
    (window cal (Target.ofRef (req i).1)).last < (req i).1.occurred.day := by
  have base := ((BatchChronology.exact ..).mp w).2.2
  have paragraph := ((BatchFields.exact ..).mp base).1
  have ans := ((BatchParagraphs.exact ..).mp paragraph).1.2.2 i
  exact after_deadline cal s _ (req i).1 (BatchCalendarBook.after_payments _ _ _ es rs valid)
    x.1.ledger a.knownThrough (req i).2 (x.1.views i) ans

end Obligations.Audit.BatchCalendarDelay
