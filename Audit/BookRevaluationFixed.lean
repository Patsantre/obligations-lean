import Audit.BookRevaluationJoint

namespace Obligations.Audit.BookRevaluation
open Consistency Composition PaymentAllocation PaymentComponents DesignatedPayment WireConsistency
open BookWires BookPayments BookReadings WireBook
open Surety (Moment)
variable {K P I B L : Type} {s : Sales K P I} [DecidableEq K] [DecidableEq B]
  (w : Book s B L)
open CurrencyPayment
variable (r : Profile)
variable (f : Side → Clause)
variable [DecidableEq P] (c : BookPayments.Contract) (episode : K)

def stable := ∀ i m n z, value r (f i) m z = value r (f i) n z

theorem fixed_dates (dates : ∀ i n, (f i).fix n = (f i).terms.fixing) : stable r f := by
  intro i m n z
  simp [value,terms,BookCurrency.atDay,dates]

theorem same_debt {a b : Position} {day : Nat} (ok : marked r f a day)
    (e : reprice r f a day = .ok b) : b.debts = a.debts := by
  obtain ⟨mb,units,_,items⟩ := repriced r f e
  funext i
  have eq := mb i
  rw [units,ok] at eq
  exact (items i).trans (by rw [← Except.ok.inj eq])

theorem skipped {cut previous : Nat} {x : Entry K B L}
    (read : w.reading = reading r) (skip : classify r cut previous x = .ok none) (i : Side) :
    contribution w cut x i = 0 := by
  unfold classify at skip
  unfold contribution
  rw [read]
  cases e : legalDay x.wire (reading r) with
  | none => simp
  | some day =>
    cases day with
    | none => simp
    | some n =>
      by_cases le : n ≤ cut
      · rw [e] at skip
        simp [Nat.not_lt_of_ge le] at skip
        split at skip <;> cases skip
      · simp [le]

theorem fixed_trace (read : w.reading = reading r) (flat : stable r f)
    (cut previous : Nat) (a : Position) (xs : List (Entry K B L)) (z : Position)
    (init : marked r f a previous) (tr : trace w r f c episode cut previous a xs z) (i : Side) :
    z.debts i = after w a.debts i (paid w cut i xs) ∧
    z.surplus i = a.surplus i + (paid w cut i xs - (a.debts i).total) := by
  induction xs generalizing a previous with
  | nil =>
    have eq := same_debt r f (fun k => (flat k cut previous _).trans (init k)) tr.1
    simp [eq,after,paid,BookWires.zero,(repriced r f tr.1).2.2.1]
  | cons x xs ih =>
    rcases tr with ⟨skip,tail⟩ | ⟨day,b,posted,⟨mid,mark,_,_,ok,_⟩,tail⟩
    · rw [paid,skipped w r read skip,Nat.zero_add]
      exact ih previous a init tail
    · have eq := same_debt r f (fun k => (flat k day previous _).trans (init k)) mark
      have surplus := (repriced r f mark).2.2.1
      have date := dated r posted
      obtain ⟨debt,cash⟩ := ih day b ok.1 tail
      have next := ok.2.1
      rw [eq] at next
      have amount : contribution w cut x i = if x.side = i then x.amount else 0 := by
        simp [contribution,read,date.1,date.2.2]
      rw [paid,amount]
      constructor
      · rw [debt,next]
        by_cases side : x.side = i <;>
          simp [update,row,after,side,WireBook.split]
      · by_cases side : x.side = i
        · subst i
          have bal := ok.2.2.2.2.2
          have used := ok.2.2.2.2.1
          simp only [row,eq,surplus,if_true] at bal used ⊢
          omega
        · have rest := (ok.2.2.2.1 i side).2
          simp [cash,rest,next,update,row,side,surplus]

theorem compatibility (read : w.reading = reading r) (flat : stable r f)
    (init : marked r f (opening w f) 0) {cut : Nat} {days : Series}
    (checked : coherent w r f c episode cut days)
    (legacy : Nat → Accounts s) (l : WireBook.Ledger w legacy) (n : Nat) (i : Side) :
    (days n).debts i = (legacy (min n cut)).debt i ∧
    (days n).surplus i = paid w (min n cut) i w.rows - (w.opening.debt i).total := by
  rw [exact_balance w _ _ l]
  simpa only [opening,Nat.zero_add,closing,after] using
    fixed_trace w r f c episode read flat _ _ _ _ _ init (checked n).2 i

end Obligations.Audit.BookRevaluation
