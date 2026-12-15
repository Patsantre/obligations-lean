import Audit.BookCurrencyJoint

namespace Obligations.Audit.BookUse
open Consistency Composition PaymentAllocation PaymentComponents DesignatedPayment WireConsistency
open BookWires BookPayments BookReadings WireBook
open Surety (Moment)
variable {K P I B L : Type} {s : Sales K P I} [DecidableEq K] [DecidableEq B]
  (w : Book s B L)
open WireTransferParagraphs UseInterestConsistency
variable (h : Horizon) (previous : Accounts s) (terms : UseTerms) (x : Row)

def input : Assessment (UseInterestConsistency.History s) Unit :=
  ⟨⟨⟨x.side,previous,terms.startDay⟩,terms.regime,terms.calendar,terms.capitalization,
    terms.rounding,x.amount⟩,⟨x.day,0⟩,h.known,()⟩

def ready :=
  (collect w h.cut.day w.rows).head? = some x ∧
  h.known.before h.cut = false ∧
  close (input h previous terms x).history x.day = .ok ⟨x.side,w.opening,x.day⟩

theorem registered :
    Paragraphs.Specializes (period (s := s)) (Paragraphs.entry ⟨.performance,11⟩).statement := by
  repeat first | exact .direct | apply Paragraphs.Specializes.typeArg | apply Paragraphs.Specializes.arg

def result : Balances :=
  let debt := w.opening.debt x.side
  let p := debt.settle x.amount (w.opening.charges x.side).priority
  ⟨debt,p.remaining,w.opening.debt (other x.side),p.unapplied⟩

theorem first (valid : ready w h previous terms x) :
    ∃ tail, collect w h.cut.day w.rows = x :: tail ∧
      events w h = transfer w w.opening.debt x :: project w (update w w.opening.debt x) tail := by
  have head := valid.1
  unfold events
  cases e : collect w h.cut.day w.rows with
  | nil => rw [e] at head; contradiction
  | cons y ys =>
    rw [e] at head
    cases head
    exact ⟨ys,rfl,rfl⟩

theorem closed (valid : ready w h previous terms x) :
    ∃ n, accrued (input h previous terms x).history x.day = .ok n ∧
      w.opening.debt x.side = addInterest (previous.debt x.side) n ∧
      w.opening.debt (other x.side) = previous.debt (other x.side) ∧
      (w.opening.charges x.side).priority = (previous.charges x.side).priority := by
  have eq := closing (input h previous terms x).history x.day
  rw [valid.2.2] at eq
  cases e : accrued (input h previous terms x).history x.day with
  | error err => rw [e] at eq; contradiction
  | ok n =>
    rw [e] at eq
    have triple := (Prod.mk.inj (Prod.mk.inj (Except.ok.inj eq)).2).2
    exact ⟨n,rfl,(Prod.mk.inj triple).1,Prod.mk.inj (Prod.mk.inj triple).2⟩

theorem witness (valid : ready w h previous terms x) :
    Witness period (input h previous terms x) (.ok (result w x)) := by
  obtain ⟨n,e,debt,otherDebt,priority⟩ := closed w h previous terms x valid
  obtain ⟨tail,vis,_⟩ := first w h previous terms x valid
  have le := in_cut w h.cut.day w.rows x (by rw [vis]; exact .head _)
  have clock := valid.2.1
  have dated : h.known.before ⟨x.day,0⟩ = false := by simp [Moment.before] at clock ⊢; omega
  obtain ⟨out,v⟩ := registered.realizable (Paragraphs.entry ⟨.performance,11⟩).proved
    (input h previous terms x) dated
  have eq := v.1.1
  change out = calculated (input h previous terms x).history x.day at eq
  unfold calculated at eq
  rw [e] at eq
  have same : out = .ok (result w x) := by
    rw [eq]
    unfold result
    rw [debt,otherDebt,priority]
    rfl
  exact same ▸ v

theorem interest_first (valid : ready w h previous terms x) :
    ∃ b, Witness period (input h previous terms x) (.ok b) ∧
      b.original = w.opening.debt x.side ∧ b.otherDebt = w.opening.debt (other x.side) ∧
      b.remaining = update w w.opening.debt x x.side ∧
      (events w h).head? = some ⟨⟨x.day,0⟩,b.original.principal-b.remaining.principal,.atPayment x.side⟩ := by
  obtain ⟨tail,_,e⟩ := first w h previous terms x valid
  refine ⟨_,witness w h previous terms x valid,rfl,rfl,?_,?_⟩
  · simp [result,update]
  · rw [e]
    simp [result,transfer,paymentPart,update]

end Obligations.Audit.BookUse
