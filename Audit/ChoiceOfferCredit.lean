import Audit.ChoiceOfferFamily

namespace Obligations.Audit.ChoiceOfferCredit
open Consistency ChoiceOfferFamily PaymentAllocation PaymentDischargeConsistency

/-- An offer and evidence of receipt are distinct facts. The payment is
designated solely for the obligation fixed by the election. -/
def payment (a : Assessment (File Party Act) Unit) (received : Bool) (other : Nat) :
    Assessment PaymentConsistency.History Unit :=
  ⟨⟨⟨a.history.offer.due,other⟩,if received then a.history.offer.offered else 0,.only .first⟩,
   a.cut,a.knownThrough,()⟩

def book (due other paid : Nat) : Account → Nat
  | .debt .first => due - paid
  | .debt .second => other
  | .unapplied => paid - due

theorem credit_exact (a : Assessment (File Party Act) Unit) (valid : domain a)
    (received : Bool) (other : Nat) (shares : Amounts) (out : Account → Nat) :
    let paid := if received then a.history.offer.offered else 0
    Composition.Witness combined (payment a received other) (shares,out) ↔
      shares = ⟨min paid a.history.offer.due,0⟩ ∧ out = book a.history.offer.due other paid := by
  let p := payment a received other
  let paid := p.history.paid
  let due := a.history.offer.due
  have cap := Nat.min_le_right paid due
  have admissible : settlement.admissible p := by
    refine ⟨valid.1,?_,cap⟩
    change min paid due ≤ due + other
    omega
  obtain ⟨⟨s,b⟩,w,rows⟩ := combined_covers_payment p admissible
  have allowed := w.1.1
  change (Order.only .first).Allows ⟨due,other⟩ (min paid due) s at allowed
  obtain ⟨_,_,total,zero⟩ := allowed
  change s.second = 0 at zero
  change s.first + s.second = min paid due at total
  have first := rows.1 Side.first
  have second := rows.1 Side.second
  have spare := rows.2
  change b (.debt .first) + s.first = due at first
  change b (.debt .second) + s.second = other at second
  change b .unapplied + (s.first + s.second) = paid at spare
  have sh : s = ⟨min paid due,0⟩ := by cases s; simp_all
  have balances : b = book due other paid := by
    funext k
    cases k with
    | unapplied => change b .unapplied = paid - due; omega
    | debt side => cases side <;> simp only [book] <;> omega
  constructor
  · intro test
    have eq := combined_outcome_unique p test.1 w.1
    cases eq
    exact ⟨sh,balances⟩
  · rintro ⟨rfl,rfl⟩
    exact sh ▸ balances ▸ w

theorem payment_registered :
    Paragraphs.Specializes PaymentConsistency.distribution
      (Paragraphs.entry ⟨.performance,14⟩).statement ∧
    Paragraphs.Specializes settlement (Paragraphs.entry ⟨.termination,1⟩).statement :=
  ⟨.direct,.direct⟩

/-- The outstanding claim follows the credited share on the selected duty.
An excess receipt cannot create a negative claim or discharge the second debt. -/
theorem residual_claim (a : Assessment (File Party Act) Unit) (valid : domain a)
    (r : Result Party Act) (wr : Composition.Witness (Family.model parts domain possible) a r)
    (received : Bool) (other : Nat) (s : Amounts) (out : Account → Nat)
    (posted : Composition.Witness combined (payment a received other) (s,out)) :
    let due := a.history.offer.due
    let pay := a.history.pay
    ∃ (same : r.fixed.content = .perform (pay due)) (cap : s.first ≤ due),
      Money.remainingClaim r.fixed pay ⟨due,s.first⟩ same (.credited cap) =
        Money.paymentDuty a.history.original.debtor a.history.original.creditor pay (out (.debt .first)) ∧
      (out (.debt .first) = 0 ↔ due ≤ (payment a received other).history.paid) := by
  obtain ⟨shares,booked⟩ := (credit_exact a valid received other s out).mp posted
  have fixed := ((Family.witness_iff ..).mp wr).1
  unfold possible at fixed
  rw [fixed,shares,booked]
  refine ⟨rfl,Nat.min_le_right _ _,?_,?_⟩
  · unfold Money.remainingClaim
    dsimp only [Money.PaymentEvent.balance,book]
    congr 1 <;> omega
  · change _ - _ = 0 ↔ _ ≤ _
    exact Nat.sub_eq_zero_iff_le

theorem journal_credit (a : Assessment (File Party Act) Unit) (valid : domain a)
    [DecidablePred a.history.original.terms.available]
    (limit : ChoiceTiming.Deadline a.history.original.terms.holder) (cal : PerformanceTerm.Calendar)
    (formed : Nat) (events : List (ChoiceTiming.Event (Content Act)))
    (first : ChoiceCalendarOrder.earliest a.history.original.terms limit cal formed a.cut.day events
      a.history.election) (received : Bool) (other : Nat) :
    let paid := if received then a.history.offer.offered else 0
    ∃ r, Composition.Witness (Family.model parts domain possible) a r ∧
      (∃ left v right, events = left ++ v :: right ∧
        ChoiceTiming.determinedAsOf a.history.original limit cal formed a.cut.day (v :: (left ++ right)) =
          some ⟨r.fixed,formed,a.history.election.day⟩) ∧
      Composition.Witness combined (payment a received other)
        (⟨min paid a.history.offer.due,0⟩,book a.history.offer.due other paid) := by
  obtain ⟨r,w,history⟩ := journal_joint a valid limit cal formed events first
  exact ⟨r,w,history,(credit_exact a valid received other _ _).mpr ⟨rfl,rfl⟩⟩

end Obligations.Audit.ChoiceOfferCredit
