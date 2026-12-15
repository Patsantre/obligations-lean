import Audit.BatchCalendarBook

namespace Obligations.Audit.BatchTiming
open Consistency Composition BatchTimeline BatchPayments BatchSettlement BatchWires
open BatchCalendar BatchWireAgreement BatchWireRegistry BatchIdentityFields
open Surety (Moment)
open WireConsistency (Reading)
variable {I P : Type} [DecidableEq P]

/-- Факты о единственном предложении, в остальном надлежащем и принятом,
устанавливаются отдельно. Совпадения сумм для этого недостаточно. -/
structure Source (P : Type) extends CalendarBook P where
  single : String → Prop

variable (src : Source P) (t : Transfer P) (day : Nat) (b : Ledger P)

def linked :=
  let e := event t day
  let c := src.toCalendarBook
  timed c e ∧ scheduled c e.payment.first b ∧ scheduled c e.payment.second b ∧
  (c.terms e.payment.first).arose ≤ day

def entire (id : String) := src.single id ∧ 0 < t.amount ∧ t.amount = t.prices.balances.first

def finding (id : String) (ns : Notices P) (before : Ledger P) (r : Answer) :=
  let e := event t day
  let c := src.toCalendarBook
  let k := e.payment.first
  let ca := BatchCalendar.assessment c e t.prices.balances.first t.prices.balances.second
  Witness (CalendarPaymentFamily.family day) ca r ∧ CalendarPaymentFamily.post ca = .ok r ∧
  (entire src t id →
    Witness EarlyPerformanceConsistency.early (offer c k day) ⟨timing c k day,false,false⟩ ∧
    r.2 (.debt .first) = 0 ∧ r.2 .unapplied = 0 ∧
    ∃ l, Setoff.evaluate (write before e r) ns e.stamp = .ok l ∧
      opening e.stamp e.stamp l k = some 0)

theorem agree (id : String) (ns : Notices P) (before : Ledger P) (r : Answer)
    (dates : linked src t day b) (initial : matchesOpening t day ns before)
    (ok : accepted ns before (event t day) r) : finding src t day id ns before r := by
  obtain ⟨l,x,y,run,f,g,w,post⟩ := calendar _ _ _ _ _ dates.1 ok
  have one := Option.some.inj (f.symm.trans (initial l run).1)
  have two := Option.some.inj (g.symm.trans (initial l run).2)
  subst x; subst y
  refine ⟨w,post,?_⟩
  rintro ⟨_,_,amount⟩
  have pair := (CalendarPaymentFamily.outcome_exact (BatchCalendar.assessment src.toCalendarBook (event t day) t.prices.balances.first t.prices.balances.second) r).mp w
  have none : r.1.second = 0 := pair.1.1.2.2.2
  have used : r.1.total = min t.amount t.prices.balances.first := pair.1.1.2.2.1
  have balance : r.2 (.debt .first) + r.1.first = t.prices.balances.first := pair.1.2.2.1 .first
  have cash : r.2 .unapplied + r.1.total = t.amount := pair.1.2.2.2
  have zero : r.2 (.debt .first) = 0 ∧ r.2 .unapplied = 0 := by
    simp only [PaymentAllocation.Amounts.total,none,Nat.add_zero] at used cash
    omega
  obtain ⟨_,next,_,_,eval,rows⟩ := ok
  exact ⟨full _ _ _ dates.2.2.2,zero.1,zero.2,next,eval,rows.1.trans (congrArg some zero.1)⟩

variable (s : Archive P) (req : I → Request P) (cut : Moment)
  (reading : Reading) (reg : Register P) (docs : List String)
  (a : Assessment (BatchParagraphs.Input P) Unit) (rs : List Answer)

def consistent := ∀ n k d, (rows reading cut.day reg docs).get? n = some (k,d) →
  linked src (reg.lookup k) d a.history.1

def reports := ∀ n k d, (rows reading cut.day reg docs).get? n = some (k,d) →
  ∃ r, rs.get? n = some r ∧ finding src (reg.lookup k) d k a.history.2
    (prior cut reading reg docs a rs n) r

def model :=
  let m := BatchWireRegistry.model s req cut reading reg docs
  {m with
    admissible := fun y => m.admissible y ∧ consistent src cut reading reg docs y
    possible := fun y z => m.possible y z ∧ consistent src cut reading reg docs y ∧
      reports src cut reading reg docs y z.1}

theorem exact (x : Base I P) :
    Witness (model src s req cut reading reg docs) a (rs,x) ↔
      Witness (BatchWireRegistry.model s req cut reading reg docs) a (rs,x) ∧
      consistent src cut reading reg docs a := by
  constructor
  · exact fun h => ⟨⟨h.1.1,h.2⟩,h.1.2.1⟩
  rintro ⟨w,dates⟩
  refine ⟨⟨w.1,dates,?_⟩,w.2⟩
  intro n k d hit
  have item : (events reading cut.day reg docs).get? n = some (event (reg.lookup k) d) := by
    rw [events,List.get?_map,hit]
    rfl
  obtain ⟨r,index,ok⟩ := BatchTimeline.at_index _ _ _ _ _ w.1.1.2.1 n item
  exact ⟨r,index,agree _ _ _ _ _ _ _ _ (dates n k d hit) (w.1.2.2.1 n k d hit) ok⟩

theorem realizable : JointlyRealizable (model src s req cut reading reg docs) := by
  rintro y ⟨valid,dates⟩
  obtain ⟨⟨ys,x⟩,w⟩ := BatchWireRegistry.realizable s req cut reading reg docs y valid
  exact ⟨(ys,x),(exact src s req cut reading reg docs y ys x).mpr ⟨w,dates⟩⟩

theorem determined (x y : List Answer × Base I P)
    (u : Witness (model src s req cut reading reg docs) a x)
    (v : Witness (model src s req cut reading reg docs) a y) : x = y :=
  BatchWireRegistry.determined s req cut reading reg docs a x y ⟨u.1.1,u.2⟩ ⟨v.1.1,v.2⟩

theorem interest (x : Base I P) (w : Witness (model src s req cut reading reg docs) a (rs,x))
    (n : Nat) (id : String) (d : Nat) (hit : (rows reading cut.day reg docs).get? n = some (id,d))
    (i : I) (same : (queries s req i).key = (event (reg.lookup id) d).payment.first ∨
      (queries s req i).key = (event (reg.lookup id) d).payment.second) :
    let q := queries s req i
    ∃ c account, x.1.ledger.book.history q.key q.cut a.knownThrough = .ok c ∧
      c.bindAccount q.terms q.order = .ok account ∧
      account.claims q.file q.cut a.knownThrough = .ok (x.1.views i).2 ∧
      ∀ day ≤ (window src.toCalendarBook q.key).last, ∀ order,
        let part := (c.schedule.portions .atEvent ⟨day,order⟩).2
        part.hi - part.lo = 0 := by
  let es := events reading cut.day reg docs
  have old : Witness (BatchChronology.model s req cut es) a (rs,x) := ⟨w.1.1.1,w.2⟩
  have dates := w.1.2.1 n id d hit
  have original : scheduled src.toCalendarBook (queries s req i).key a.history.1 := by
    rcases same with eq | eq
    · rw [eq]; exact dates.2.1
    · rw [eq]; exact dates.2.2.1
  have paid := BatchCalendarBook.after_payments _ _ _ es rs original
  have base := ((BatchChronology.exact ..).mp old).2.2
  have final := BatchCalendarBook.after_offsets _ _ _ _ _ _ base.1.1.1.1 paid
  obtain ⟨_,_,_,c,account,read,_,bound,out⟩ := BatchChronology.history _ _ _ _ _ _ _ old i
  exact ⟨c,account,read,bound,out,fun day le order =>
    BatchCalendarBook.before_due _ _ _ final _ _ _ read day order le⟩

end Obligations.Audit.BatchTiming
