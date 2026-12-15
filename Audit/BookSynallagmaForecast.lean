import Audit.BookSynallagmaProtection
namespace Obligations.Audit.BookSynallagma
open PerformanceTerm ReciprocalPerformance
variable {P A : Type} (s : Exchange P A) (t : Terms) (j : Journal) (day : Nat)

def deal (d : Deadline) (c : Calendar) : Terms :=
  { deadline := fun i => match i with
      | .provider => d
      | .customer => .afterFullCounterperformance .immediate
    calendar := c }

def research (amount : Nat) (pos : 0 < amount) : Exchange Nat Nat :=
  ⟨0,1,1,amount,by decide,pos,id,id⟩

def risk (known warn : Nat) (h : known ≤ warn) : Forecast :=
  ⟨.provider,known,1,none,warn,h,.received warn⟩

def refuses (price : Nat) (pos : 0 < price) (d : Deadline) (cal : Calendar)
    (known warn : Nat) (hw : known ≤ warn) (sent : Nat) :=
  exercised (research price pos) (deal d cal) [] .customer .refuse
    (some (risk known warn hw)) (.received sent) price sent

variable (price : Nat) (pos : 0 < price) (cal : Calendar)
    (known warn : Nat) (hw : known ≤ warn) (sent : Nat)

theorem early (d : Deadline) (w : Window)
    (period : d.period (research price pos) [] .provider cal sent = .ok (.determined w))
    (future : sent ≤ w.last) (timely : warn ≤ sent) :
    refuses price pos d cal known warn hw sent = .ok price := by
  let s := research price pos
  let t := deal d cal
  let f := risk known warn hw
  have a : remaining s [] .customer sent = price := by
    simp [s,research,remaining,supplied,Exchange.total]
  have b : remaining s [] .provider sent = 1 := by
    simp [s,research,remaining,supplied,Exchange.total]
  have wt : f.warningAt sent = .timely := by
    simp [f,risk,Forecast.warningAt,UnilateralExercise.Delivery.day,Option.any,hw,timely]
  have per : (t.deadline .provider).period s [] .provider t.calendar sent = .ok (.determined w) := period
  have init : protection s t [] .customer .refuse (some f) sent (some price) =
      .ok ⟨price,.timely⟩ := by
    have sc : t.scope .customer .refuse = .proportional := rfl
    have rel : t.relation = .exchange := rfl
    have k : f.knownOn ≤ sent := Nat.le_trans hw timely
    have p : f.performer = .provider := rfl
    have c : f.clearedOn = none := rfl
    have v : f.threatenedQty = 1 := rfl
    simp [protection,sc,rel,a,b,Side.other,per,bind,Except.bind,pure,Except.pure,
      Except.mapError,Option.elim,Nat.ne_of_gt pos,wt,k,p,c,v,Option.any]
    have z : w.last.decLt sent = isFalse (Nat.not_lt_of_ge future) := Subsingleton.elim _ _
    rw [z]
    simp [wt,k,p,c,v,Option.any]
    split
    · rename_i err h
      change (if price ≤ 1 * price then Except.ok price else Except.ok (1 * price) : Except Issue Nat) = .error err at h
      simp at h
    rename_i x h
    change (if price ≤ 1 * price then Except.ok price else Except.ok (1 * price) : Except Issue Nat) = .ok x at h
    simp at h
    simp [h]
  change exercised s t [] .customer .refuse (some f) (.received sent) price sent = _
  simp [exercised,UnilateralExercise.Delivery.day,init,Nat.ne_of_gt pos,bind,Except.bind,pure,Except.pure]

theorem calendar_refusal (date count : Nat) (hc : 0 < count)
    (timely : warn ≤ sent) (future : sent ≤ date + count) :
    refuses price pos (.agreed (.daysAfterDate date count hc)) cal known warn hw sent = .ok price := by
  obtain ⟨w,e,_,bound,_⟩ := daysAfterDate_realizes cal date count sent hc
  exact early price pos cal known warn hw sent _ w
    (by simp [Deadline.period,e]) (Nat.le_trans future bound) timely

theorem uncertain (date count : Nat) (hc : 0 < count) (future : sent < date) :
    refuses price pos (.agreed (.afterEvent ⟨some date,none⟩ (.calendarDays count hc)))
      cal known warn hw sent = .ok 0 := by
  have t : (Trigger.mk (some date) none).dateAsOf sent = none := by
    change (if date ≤ sent then some date else none) = none
    rw [if_neg (by omega)]
  simp [refuses,exercised,protection,deal,Deadline.period,Side.other,Term.schedule,t,
    UnilateralExercise.Delivery.day,Option.elim,remaining,supplied,Exchange.total,research,
    Nat.ne_of_gt pos,bind,Except.bind,pure,Except.pure,Except.mapError]

end Obligations.Audit.BookSynallagma
