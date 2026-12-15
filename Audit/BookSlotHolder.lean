import Audit.BookSlotReview
namespace Obligations.Audit.BookSlot
open ChoiceOfPerformance ChoiceTiming PerformanceTerm Consistency Composition

variable {P : Type} (a : ChoiceOfPerformance.Alternative P) [DecidablePred a.available]
  (lim : Deadline a.holder) (cal : Calendar) (formed cut day : Nat)
  (f : Form) (p : P)

def succeeds (holder : Holder) (form : Form) : Prop :=
  match holder,form with
  | .debtor,.notice .creditor _ => True
  | .creditor,.byPerformance _ | .thirdParty,.byPerformance _ => True
  | _,_ => False

theorem on_time (dateEq : f.day = some day) (start : formed ≤ day) (endAt : day ≤ cut)
    (openNow : lim.phase cal day = .originalHolder) :
    (∃ e, (Event.mk f p).election a lim cal formed cut = some e) ↔
      a.available p ∧ f.actor = a.holder := by
  by_cases ok : a.available p <;> by_cases who : f.actor = a.holder <;>
    simp [Event.election,dateEq,start,endAt,openNow,guard,bind,Option.bind,pure,ok,who]

theorem after_deadline (dateEq : f.day = some day) (start : formed ≤ day) (endAt : day ≤ cut)
    (miss : lim.phase cal day = .successor) :
    (∃ e, (Event.mk f p).election a lim cal formed cut = some e) ↔
      a.available p ∧ succeeds a.holder f := by
  by_cases ok : a.available p
  · simp [Event.election,dateEq,start,endAt,miss,guard,bind,Option.bind,pure,ok]
    cases a.holder <;> rcases f with (_|_|_)|_ <;>
      first | exact iff_of_true rfl trivial | exact iff_of_false (by intro h; cases h) id
  simp [Event.election,dateEq,start,endAt,guard,bind,Option.bind,pure,ok]

end Obligations.Audit.BookSlot
