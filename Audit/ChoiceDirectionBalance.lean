import Audit.ChoiceOfferCredit
import Audit.PaymentDirectionConsistency

namespace Obligations.Audit.ChoiceDirectionBalance
open Consistency ChoiceOfferFamily ChoiceOfferCredit PaymentAllocation PaymentDirectionConsistency PaymentDischargeConsistency

/-- A remaining amount must come from a successful posting under a version
of the direction and from the same duty as the recorded choice. -/
def reachable (a : Assessment (File Party Act) Unit) (received : Bool) (other : Nat)
    (facts : Facts) (amount : Nat) : Prop :=
  let p := payment a received other
  ∃ (dir : Direction Side) (shares : Amounts) (out : Account → Nat) (r : Result Party Act),
    report p {facts with direction := dir} = .ok (shares,out) ∧
    Composition.Witness (Family.model parts domain possible) a r ∧
    ∃ (same : r.fixed.content = .perform (a.history.pay a.history.offer.due))
      (cap : shares.first ≤ a.history.offer.due),
      Money.remainingClaim r.fixed a.history.pay ⟨a.history.offer.due,shares.first⟩ same (.credited cap) =
        Money.paymentDuty r.fixed.debtor r.fixed.creditor a.history.pay amount ∧
      out (.debt .first) = amount

variable (a : Assessment (File Party Act) Unit) (valid : domain a) (received : Bool) (other : Nat) (f : Facts)

theorem reachable_iff (n : Nat) :
    reachable a received other f n ↔
      ∃ (dir : Direction Side) (s : Amounts) (out : Account → Nat),
        report (payment a received other) {f with direction := dir} = .ok (s,out) ∧ out (.debt .first) = n := by
  constructor
  · rintro ⟨dir,s,out,_,posted,_,_,_,_,hn⟩
    exact ⟨dir,s,out,posted,hn⟩
  · rintro ⟨dir,s,out,posted,rfl⟩
    obtain ⟨k,_,w⟩ := (report_iff_witness _ _ valid.1 _ _).mp posted
    have row := w.1.2.2.1 Side.first
    change out (.debt .first) + s.first = a.history.offer.due at row
    obtain ⟨r,rw⟩ := joint a valid
    have fixed := ((Family.witness_iff ..).mp rw).1
    unfold possible at fixed
    refine ⟨dir,s,out,r,posted,rw,by rw [fixed],by omega,?_,rfl⟩
    unfold Money.remainingClaim
    dsimp only [Money.PaymentEvent.balance]
    congr 1 <;> omega

theorem bounds (n : Nat) (h : reachable a received other f n) :
    a.history.offer.due - (payment a received other).history.paid ≤ n ∧ n ≤ a.history.offer.due := by
  obtain ⟨dir,s,out,posted,rfl⟩ := (reachable_iff a valid received other f n).mp h
  obtain ⟨k,_,w⟩ := (report_iff_witness _ _ valid.1 _ _).mp posted
  have one := w.1.2.2.1 Side.first
  have total := w.1.2.2.2
  change out (.debt .first) + s.first = a.history.offer.due at one
  change out .unapplied + (s.first + s.second) = (payment a received other).history.paid at total
  omega

theorem sharp (designations : ∀ side, ({f with direction := .atPayment side} : Facts).order a.cut.day =
    .ok (.only side)) :
    reachable a received other f (a.history.offer.due - (payment a received other).history.paid) ∧
    reachable a received other f a.history.offer.due := by
  let p := payment a received other
  have witness (side : Side) :
      ∃ s out, report p {f with direction := .atPayment side} = .ok (s,out) ∧
        (Order.only side).Allows p.history.balances
          (min p.history.paid (room (.only side) p.history.balances)) s ∧
        out (.debt .first) + s.first = a.history.offer.due := by
    let atSide := {p with history := {p.history with order := .only side}}
    have admissible : settlement.admissible atSide := by
      refine ⟨valid.1,?_⟩
      cases side with
      | first =>
        change min p.history.paid p.history.balances.first ≤ _ ∧ min p.history.paid p.history.balances.first ≤ _
        simp only [Amounts.total]; omega
      | second =>
        change min p.history.paid p.history.balances.second ≤ _ ∧ min p.history.paid p.history.balances.second ≤ _
        simp only [Amounts.total]; omega
    obtain ⟨⟨s,out⟩,w,rec⟩ := combined_covers_payment atSide admissible
    exact ⟨s,out,(report_iff_witness p _ valid.1 _ _).mpr ⟨_,designations side,w⟩,w.1.1,rec.1 .first⟩
  constructor <;> apply (reachable_iff a valid received other f _).mpr
  · obtain ⟨s,out,posted,ok,row⟩ := witness .first
    have total := ok.2.2.1
    have zero := ok.2.2.2
    change s.first + s.second = min p.history.paid a.history.offer.due at total
    change s.second = 0 at zero
    exact ⟨_,s,out,posted,by change _ = _ - p.history.paid; omega⟩
  · obtain ⟨s,out,posted,ok,row⟩ := witness .second
    have zero := ok.2.2.2
    change s.first = 0 at zero
    exact ⟨_,s,out,posted,by omega⟩

theorem unique_balance_iff (designations : ∀ side,
    ({f with direction := .atPayment side} : Facts).order a.cut.day = .ok (.only side)) :
    (∃ n, reachable a received other f n ∧ ∀ m, reachable a received other f m → m = n) ↔
      a.history.offer.due = 0 ∨ (payment a received other).history.paid = 0 := by
  obtain ⟨low,high⟩ := sharp a valid received other f designations
  constructor
  · rintro ⟨n,_,only⟩
    have same := (only _ low).trans (only _ high).symm
    omega
  · intro zero
    refine ⟨_,high,fun m hm => ?_⟩
    have range := bounds a valid received other f m hm
    omega

/-- Each row retains the accounting error if its direction does not yield
a posting. Duplicate balances can arise under distinct directions. -/
def balanceFor (p : Assessment PaymentConsistency.History Unit) (f : Facts) (dir : Direction Side) :=
  (report p {f with direction := dir}).map (fun row => row.2 (.debt .first))

def balanceCases (p : Assessment PaymentConsistency.History Unit) (f : Facts) :=
  [balanceFor p f (.atPayment .first), balanceFor p f (.atPayment .second), balanceFor p f .absent]

theorem cases_exact (p : Assessment PaymentConsistency.History Unit) (f : Facts) (result : Except Unresolved Nat) :
    result ∈ balanceCases p f ↔ ∃ dir, balanceFor p f dir = result := by
  have same (d e : Direction Side) (order : ({f with direction := d} : Facts).order p.cut.day =
      ({f with direction := e} : Facts).order p.cut.day) : balanceFor p f d = balanceFor p f e := by
    unfold balanceFor report Facts.post PairTiming.credit
    change (((({f with direction := d} : Facts).order p.cut.day).bind _).map _).map _ = _
    rw [order]
    rfl
  simp only [balanceCases,List.mem_cons,List.not_mem_nil,or_false]
  constructor
  · rintro (rfl | rfl | rfl) <;> exact ⟨_,rfl⟩
  · rintro ⟨dir,rfl⟩
    cases dir with
    | absent => exact Or.inr (Or.inr rfl)
    | late => exact Or.inr (Or.inr (same _ _ (same_selection f p.cut.day .first).2))
    | atPayment side => cases side <;> simp
    | promptlyAfter side =>
      rw [same _ _ (same_selection f p.cut.day side).1]
      cases side <;> simp

theorem cases_reachable (n : Nat) :
    Except.ok n ∈ balanceCases (payment a received other) f ↔ reachable a received other f n := by
  rw [cases_exact,reachable_iff a valid]
  constructor
  · rintro ⟨dir,h⟩
    unfold balanceFor at h
    cases posted : report (payment a received other) {f with direction := dir} with
    | error err => simp [posted,Except.map] at h
    | ok row => exact ⟨dir,row.1,row.2,posted,by simpa [posted,Except.map] using h⟩
  · rintro ⟨dir,s,out,posted,rfl⟩
    exact ⟨dir,by simp [balanceFor,posted,Except.map]⟩

theorem cases_journal (n : Nat) [DecidablePred a.history.original.terms.available]
    (limit : ChoiceTiming.Deadline a.history.original.terms.holder) (cal : PerformanceTerm.Calendar)
    (formed : Nat) (events : List (ChoiceTiming.Event (Content Act)))
    (first : ChoiceCalendarOrder.earliest a.history.original.terms limit cal formed a.cut.day events
      a.history.election) :
    Except.ok n ∈ balanceCases (payment a received other) f ↔
      ∃ (r : Result Party Act), ∃ left v right, ∃ (dir : Direction Side) (shares : Amounts) (out : Account → Nat),
        events = left ++ v :: right ∧
        ChoiceTiming.determinedAsOf a.history.original limit cal formed a.cut.day (v :: (left ++ right)) =
          some ⟨r.fixed,formed,a.history.election.day⟩ ∧
        Composition.Witness (Family.model parts domain possible) a r ∧
        report (payment a received other) {f with direction := dir} = .ok (shares,out) ∧
        out (.debt .first) = n := by
  rw [cases_reachable a valid,reachable_iff a valid]
  constructor
  · rintro ⟨dir,s,out,posted,hn⟩
    obtain ⟨r,w,left,v,right,hist,chosen⟩ := journal_joint a valid limit cal formed events first
    exact ⟨r,left,v,right,dir,s,out,hist,chosen,w,posted,hn⟩
  · rintro ⟨_,_,_,_,dir,s,out,_,_,_,posted,hn⟩
    exact ⟨dir,s,out,posted,hn⟩

private def sample (paid : Nat) : Assessment PaymentConsistency.History Unit :=
  ⟨⟨⟨100,100⟩,paid,.only .first⟩,⟨6,0⟩,⟨6,0⟩,()⟩
private def equalDue : Facts := ⟨.dated 4 4,.unsecured,.unsecured,fun _ => false,.absent⟩

example : balanceCases (sample 60) equalDue = [.ok 40,.ok 100,.ok 70] ∧
    balanceCases (sample 61) equalDue = [.ok 39,.ok 100,.error .fractionalUnit] ∧
    balanceCases (sample 60) {equalDue with expired := fun _ => true} =
      [.ok 40,.ok 100,.error .bothTimeBarredWithoutDesignation] := ⟨rfl,rfl,rfl⟩

end Obligations.Audit.ChoiceDirectionBalance
