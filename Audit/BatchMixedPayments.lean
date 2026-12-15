import Audit.BatchHandovers

namespace Obligations.Audit.BatchMixedPayments
open Consistency Composition BatchTimeline BatchPayments BatchSettlement BatchIdentityFields
open WireConsistency (Reading)
open Surety (Moment)

inductive Line (P Q R : Type) where
  | wire (t : BatchWires.Transfer P) (day : Nat)
  | cash (c : BatchHandovers.Cash P Q R)

variable {I P Q R : Type} [DecidableEq P]
def toEvent : Line P Q R → Event P
  | .wire t d => BatchWires.event t d
  | .cash c => BatchHandovers.event c

variable (src : BatchTiming.Source P) (cut : Moment) (reading : Reading)
  (ns : Notices P) (b : Ledger P)

def ready (id : String) : Line P Q R → Prop
  | .wire t d => BatchWires.visible t reading cut.day = some d ∧
    BatchTiming.linked src t d b ∧ BatchWireAgreement.matchesOpening t d ns b
  | .cash c => c.history.receiptId = id ∧ BatchHandovers.valid c ∧
    BatchHandovers.aligned c ns b ∧ BatchCalendar.timed src.toCalendarBook (BatchHandovers.event c) ∧
    BatchCalendar.scheduled src.toCalendarBook (BatchHandovers.event c).payment.first b ∧
    BatchCalendar.scheduled src.toCalendarBook (BatchHandovers.event c).payment.second b

def entry (id : String) (r : Answer) : Line P Q R → Prop
  | .wire t d => BatchWireAgreement.joint t reading cut.day d ns b r ∧
    BatchTiming.finding src t d id ns b r
  | .cash c => (∃ o, BatchHandovers.report c ns b r o) ∧
    Witness (CalendarPaymentFamily.family c.history.day)
      (BatchCalendar.assessment src.toCalendarBook (BatchHandovers.event c)
        (BatchHandovers.balances c).first (BatchHandovers.balances c).second) r

theorem agree (id : String) (r : Answer) (line : Line P Q R)
    (h : ready src cut reading ns b id line) (ok : accepted ns b (toEvent line) r) :
    entry src cut reading ns b id r line := by
  cases line with
  | wire t d =>
    obtain ⟨known,dates,prior⟩ := h
    exact ⟨BatchWireAgreement.agree t reading cut.day d ns b r prior ok known,
      BatchTiming.agree src t d b id ns b r dates prior ok⟩
  | cash c =>
    obtain ⟨_,valid,prior,timed,_⟩ := h
    obtain ⟨l,x,y,run,f,g,calendar,_⟩ := BatchCalendar.calendar _ _ _ _ _ timed ok
    have one := Option.some.inj (f.symm.trans (prior l run).1)
    have two := Option.some.inj (g.symm.trans (prior l run).2)
    subst x
    subst y
    exact ⟨BatchHandovers.realize c ns b r valid prior ok,calendar⟩

variable (plan : String → Line P Q R)
def events (ks : List String) := ks.map (fun k => toEvent (plan k))

def rows (check : Ledger P → String → Answer → Line P Q R → Prop)
    (plan : String → Line P Q R) : Ledger P → List String → List Answer → Prop
  | _,[],[] => True
  | book,k::ks,r::rs => check book k r (plan k) ∧
      rows check plan (write book (toEvent (plan k)) r) ks rs
  | _,_,_ => False

def checked := rows (fun book k _ => ready src cut reading ns book k) plan
def reports := rows (entry src cut reading ns) plan

theorem assemble (ks : List String) (rs : List Answer)
    (h : checked src cut reading ns plan b ks rs)
    (ok : path ns b (events plan ks) rs) :
    reports src cut reading ns plan b ks rs := by
  induction ks generalizing b rs with
  | nil => cases rs <;> exact h
  | cons k ks ih =>
    cases rs with
    | nil => exact h
    | cons r rs =>
      change accepted ns b (toEvent (plan k)) r ∧ path ns (write b (toEvent (plan k)) r)
        (events plan ks) rs at ok
      exact ⟨agree src cut reading ns b k r (plan k) h.1 ok.1,ih _ _ h.2 ok.2⟩


variable (s : Archive P) (req : I → Request P) (docs : List String)

def model :=
  let ids := BatchWires.unique docs
  let es := events plan ids
  let m := BatchChronology.model s req cut es
  {m with
    admissible := fun a => m.admissible a ∧ ∀ rs,
      replay a.history.2 a.history.1 es = some rs →
        checked src cut reading a.history.2 plan a.history.1 ids rs
    possible := fun a z => m.possible a z ∧
      checked src cut reading a.history.2 plan a.history.1 ids z.1 ∧
      reports src cut reading a.history.2 plan a.history.1 ids z.1}

theorem realizable : JointlyRealizable (model src cut reading plan s req docs) := by
  rintro a ⟨ha,valid⟩
  obtain ⟨⟨rs,x⟩,w⟩ := BatchChronology.realizable s req cut _ a ha
  have check := valid rs ((BatchChronology.exact ..).mp w).2.1
  exact ⟨(rs,x),⟨w.1,check,assemble src cut reading _ _ plan _ rs check w.1.2.1⟩,w.2⟩

theorem determined (a : Assessment (BatchParagraphs.Input P) Unit) (x y : List Answer × Base I P)
    (wx : Witness (model src cut reading plan s req docs) a x)
    (wy : Witness (model src cut reading plan s req docs) a y) : x = y :=
  BatchChronology.determined s req cut (events plan (BatchWires.unique docs)) a x y
    ⟨wx.1.1,wx.2⟩ ⟨wy.1.1,wy.2⟩

theorem repeat_id (xs ys : List String) (k : String) (mem : k ∈ xs) :
    model src cut reading plan s req (xs ++ k :: ys) =
    model src cut reading plan s req (xs ++ ys) := by
  unfold model
  rw [BatchStatement.repeat_id xs ys k mem]

end Obligations.Audit.BatchMixedPayments
