import Audit.PaymentSuretyHearing

namespace Obligations.Audit.PaymentSuretyMoments
open Consistency Surety PaymentSuretyBook PaymentSuretyReplay PaymentSuretyHearing

/-- Отметка зачисления уточняет день той же платёжной операции. -/
structure TimedPayment extends Payment where
  withinDay : Nat

def TimedPayment.time (p : TimedPayment) : Moment := ⟨p.day,p.withinDay⟩

def Ordered : List TimedPayment → Prop
  | [] => True
  | p :: ps => (∀ q ∈ ps, q.time.before p.time = false) ∧ Ordered ps

def paymentsAt (cut : Moment) (events : List TimedPayment) : List Payment :=
  (events.filter (fun p => !(cut.before p.time))).map TimedPayment.toPayment

private theorem past_future (cut : Moment) (p : TimedPayment) (ps : List TimedPayment)
    (future : cut.before p.time = true) (order : ∀ q ∈ ps, q.time.before p.time = false) :
    paymentsAt cut ps = [] := by
  induction ps with
  | nil => rfl
  | cons q qs ih =>
    have rel := order q (.head _)
    have skip : cut.before q.time = true := by
      simp [Moment.before] at future rel ⊢
      omega
    simpa [paymentsAt,List.filter,skip] using ih (fun r mem => order r (.tail _ mem))

private theorem trace_prefix [DecidableEq K] {other : Security.Installments K P}
    (cut : Moment) (events : List TimedPayment) (ord : Ordered events)
    {f : RecoveryFile K P} {prev : Nat} {es : List Entry}
    (tr : Trace other f prev (events.map TimedPayment.toPayment) es) :
    Trace other f prev (paymentsAt cut events) (es.take (paymentsAt cut events).length) := by
  induction events generalizing f prev es with
  | nil => cases tr; exact .nil
  | cons p ps ih =>
    cases tr with
    | cons valid tail =>
      cases h : cut.before p.time with
      | false =>
        simpa [paymentsAt,List.filter,h,List.take] using Trace.cons valid (ih ord.2 tail)
      | true =>
        have empty := past_future cut p ps h ord.1
        have none : paymentsAt cut (p :: ps) = [] := by
          simpa [paymentsAt,List.filter,h] using empty
        rw [none]
        exact .nil

private theorem dated_visible (cut : Moment) (events : List TimedPayment) :
    (paymentsAt cut events).filter (fun p => decide (p.day ≤ cut.day)) = paymentsAt cut events := by
  induction events with
  | nil => rfl
  | cons p ps ih =>
    cases h : cut.before p.time with
    | true => simpa [paymentsAt,List.filter,h] using ih
    | false =>
      have day : p.day ≤ cut.day := by simp [Moment.before,TimedPayment.time] at h; omega
      simpa [paymentsAt,List.filter,h,day] using ih

def atMoment (h : History K P) (events : List TimedPayment)
    (hearings : List (Moment × Option (Hearing K P))) (cut known : Moment) : Assessment (History K P) Unit :=
  ⟨{h with payments := paymentsAt cut events, hearing := recordedHearing h.hearing hearings cut},cut,known,()⟩

/-- Одна итоговая трасса задаёт начальный отрезок проводок и единственную
ведомость в каждый момент. Суд получает тот же отрезок и видимые возражения. -/
theorem joint_at_moments [DecidableEq K] [DecidableEq P]
    (h : History K P) (events : List TimedPayment) (same : events.map TimedPayment.toPayment = h.payments)
    (ordered : Ordered events) (ids : h.other.id ≠ h.file.loan.id)
    (valid : admissiblePayments h.file h.other h.previous h.payments)
    (hearings : List (Moment × Option (Hearing K P))) :
    ∃ es, Trace h.other h.file h.previous h.payments es ∧
      ∀ cut known : Moment, known.before cut = false →
        let a := atMoment h events hearings cut known
        ∃ book, Composition.Witness (model K P) a book ∧
          book.entries = es.take (paymentsAt cut events).length ∧
          (∀ other, Composition.Witness (model K P) a other → other = book) ∧
          ∀ hearing, a.history.hearing = some hearing →
            ∃ court, Composition.Witness SuretyConsistency.model (hearingCase a book hearing) court ∧
              book.collection = agreedCollection court.result book.parts := by
  obtain ⟨es,tr⟩ := (admissible_iff_trace ..).mp valid
  refine ⟨es,tr,?_⟩
  intro cut known clock a
  have initialTrace := trace_prefix cut events ordered (same.symm ▸ tr)
  have visible := dated_visible cut events
  rw [← visible] at initialTrace
  obtain ⟨book,w⟩ := book_realizable a ⟨clock,ids,(admissible_iff_trace ..).mpr ⟨_,initialTrace⟩⟩
  have eq := Except.ok.inj (((replay_iff_trace ..).mpr w.1.1).symm.trans ((replay_iff_trace ..).mpr initialTrace))
  rw [visible] at eq
  refine ⟨book,w,eq,fun _ v => possible_unique v.1 w.1,?_⟩
  intro hearing selected
  obtain ⟨court,judged⟩ := SuretyConsistency.surety_realizable (hearingCase a book hearing) clock
  exact ⟨court,judged,(witnesses_agree a hearing selected book court w judged).1⟩

/-- В тот же день до проводки взыскание равно 50, после зачисления 40
остаётся 10, после заявления поручителя о давности взыскание равно нулю. -/
theorem payment_then_plea_example :
    let h := (exampleAt none).history
    let events := h.payments.map (fun p => TimedPayment.mk p 2)
    let hearings := [(⟨7,3⟩,some ({secured := 1, personalLimitation := .expiryPleadedBySurety} : Hearing Nat String))]
    let atSlot := fun n => atMoment h events hearings ⟨7,n⟩ ⟨7,n⟩
    ∃ x y z, Composition.Witness (model Nat String) (atSlot 1) x ∧
      Composition.Witness (model Nat String) (atSlot 2) y ∧
      Composition.Witness (model Nat String) (atSlot 3) z ∧
      x.cash = 0 ∧ x.collection = .ok 50 ∧ y.cash = 40 ∧ y.collection = .ok 10 ∧
      z.entries = y.entries ∧ z.cash = 40 ∧ z.collection = .ok 0 := by
  intro h events hearings atSlot
  let es : List Entry := [⟨⟨7,⟨40,0⟩⟩,0⟩,⟨⟨8,⟨60,0⟩⟩,0⟩]
  have run : replay h.file h.other h.previous h.payments = .ok es := rfl
  have ord : Ordered events := by
    simp [events,h,exampleAt,Ordered,TimedPayment.time,Moment.before]
  obtain ⟨allRows,tr,each⟩ := joint_at_moments h events rfl ord (by decide)
    ((admissible_iff_trace ..).mpr ⟨es,(replay_iff_trace ..).mp run⟩) hearings
  have rows := Except.ok.inj (((replay_iff_trace ..).mpr tr).symm.trans run)
  obtain ⟨x,wx,ex,_⟩ := each ⟨7,1⟩ ⟨7,1⟩ rfl
  obtain ⟨y,wy,ey,_⟩ := each ⟨7,2⟩ ⟨7,2⟩ rfl
  obtain ⟨z,wz,ez,_⟩ := each ⟨7,3⟩ ⟨7,3⟩ rfl
  rw [rows] at ex ey ez
  change x.entries = [] at ex
  change y.entries = [⟨⟨7,⟨40,0⟩⟩,0⟩] at ey
  change z.entries = [⟨⟨7,⟨40,0⟩⟩,0⟩] at ez
  obtain ⟨_,cx,_,_,rx⟩ := wx.1
  obtain ⟨_,cy,_,_,ry⟩ := wy.1
  obtain ⟨_,cz,_,_,rz⟩ := wz.1
  refine ⟨x,y,z,wx,wy,wz,?_,?_,?_,?_,ez.trans ey.symm,?_,?_⟩
  · rw [cx,ex]; rfl
  · rw [rx,ex]; rfl
  · rw [cy,ey]; rfl
  · rw [ry,ey]; rfl
  · rw [cz,ez]; rfl
  · rw [rz,ez]; rfl

end Obligations.Audit.PaymentSuretyMoments
