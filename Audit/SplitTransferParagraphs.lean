import Audit.DesignatedTransferParagraphs
import Audit.PaymentDirectionConsistency

namespace Obligations.Audit.SplitTransferParagraphs
open PaymentAllocation PaymentComponents Consistency PaymentDischargeConsistency PaymentDirectionConsistency

structure History where
  debts : Side → Debt
  priorities : Side → Priority
  transfer : PerformanceCosts.Transfer
  received : Surety.Moment
  direction : Facts

structure Outcome where
  shares : Amounts
  accounts : Account → Nat
  remaining : Side → Debt
  debit : Nat

def portion (s : Amounts) : Side → Nat
  | .first => s.first
  | .second => s.second

def assessment (a : Assessment History Unit) : Assessment PaymentConsistency.History Unit :=
  ⟨⟨⟨(a.history.debts .first).total,(a.history.debts .second).total⟩,
    a.history.transfer.receivedBySeller,.proportional⟩,a.cut,a.knownThrough,()⟩

def book (a : Assessment History Unit) : Except Unresolved Outcome :=
  (report (assessment a) a.history.direction).map fun (s,out) =>
    ⟨s,out,fun i => ((a.history.debts i).settle (portion s i) (a.history.priorities i)).remaining,
      a.history.transfer.debited⟩

/-- Заранее установленная сумма процентов за просрочку погашается после
трёх обычных компонентов в любой принятой для них очередности. -/
def delayRemaining (d : Debt) (paid : Nat) :=
  d.delayInterest - (paid - (d.costs + d.useInterest + d.principal))

/-- Условия сверки следуют из назначения платежа, погашения каждого компонента
и одного банковского списания. Очерёдность может различаться по договорам. -/
def Witness (a : Assessment History Unit) (o : Outcome) : Prop :=
  (∃ k, a.history.direction.order a.cut.day = .ok k ∧ Composition.Witness combined
    {assessment a with history := {(assessment a).history with order := k}} (o.shares,o.accounts)) ∧
  (∀ i c, (o.remaining i).amount c = (a.history.debts i).amount c -
    (portion o.shares i - PerformanceCostConsistency.earlier (a.history.debts i) (a.history.priorities i) c)) ∧
  (∀ i, (o.remaining i).delayInterest = delayRemaining (a.history.debts i) (portion o.shares i) ∧
     (o.remaining i).total = o.accounts (.debt i)) ∧
  o.debit = o.shares.total + o.accounts .unapplied + a.history.transfer.senderBankFee

private theorem debt_ext (d e : Debt) (same : ∀ c, d.amount c = e.amount c)
    (delay : d.delayInterest = e.delayInterest) : d = e := by
  obtain ⟨_,_,_,_⟩ := d
  obtain ⟨_,_,_,_⟩ := e
  have x := same .costs
  have y := same .useInterest
  have z := same .principal
  simp_all [Debt.amount]

def valid (a : Assessment History Unit) :=
  a.knownThrough.before a.cut = false ∧ a.cut.before a.history.received = false

theorem book_exact (a : Assessment History Unit) (h : valid a) (o : Outcome) :
    book a = .ok o ↔ Witness a o := by
  let pa := assessment a
  have clock : pa.knownThrough.before pa.cut = false := h.1
  have reports := report_iff_witness pa a.history.direction clock
  unfold book
  change (report pa a.history.direction).map _ = _ ↔ _
  cases run : report pa a.history.direction with
  | error err =>
    constructor
    · intro impossible; contradiction
    · intro w
      have ok := (reports _ _).mpr w.1
      rw [run] at ok
      contradiction
  | ok pair =>
    obtain ⟨s,out⟩ := pair
    have both := (reports s out).mp run
    obtain ⟨k,order,shared⟩ := both
    have reconciled := shared.1.2.2
    have balance (i : Side) : out (.debt i) + portion s i = (a.history.debts i).total := by
      cases i with
      | first => exact reconciled.1 .first
      | second => exact reconciled.1 .second
    have cash : out .unapplied + s.total = a.history.transfer.receivedBySeller := reconciled.2
    let rem := fun i => ((a.history.debts i).settle (portion s i) (a.history.priorities i)).remaining
    have delay (i) : (rem i).delayInterest = delayRemaining (a.history.debts i) (portion s i) :=
      (lastInLine ..).1
    have total (i) : (rem i).total = out (.debt i) := by
      have b := balance i
      have cons := settlementConserves (a.history.debts i) (portion s i) (a.history.priorities i)
      rw [(lastInLine ..).2] at cons
      change (rem i).total + _ = _ at cons
      omega
    constructor
    · intro ok
      cases ok
      exact ⟨⟨k,order,shared⟩,fun i c => PerformanceCostConsistency.component_balance _ _ _ c,
        fun i => ⟨delay i,total i⟩,by change a.history.transfer.receivedBySeller + _ = s.total + out .unapplied + _; omega⟩
    · rintro ⟨w,components,accounts,fee⟩
      have eq := Except.ok.inj (run.symm.trans ((reports _ _).mpr w))
      obtain ⟨shares,outEq⟩ := Prod.mk.inj eq
      obtain ⟨s',out',debts,debit⟩ := o
      dsimp only at shares outEq
      subst s'
      subst out'
      have eqDebts : debts = rem := funext (fun i => debt_ext _ _
        (fun c => (components i c).trans (PerformanceCostConsistency.component_balance _ _ _ c).symm)
        ((accounts i).1.trans (delay i).symm))
      subst debts
      have debitEq : debit = a.history.transfer.debited := by
        change debit = s.total + out .unapplied + _ at fee
        unfold PerformanceCosts.Transfer.debited
        omega
      subst debit
      rfl

/-- Критерий на исходные данные для существования всей ведомости.
Для пропорции существенна представимость долей в денежных единицах. -/
def feasible (a : Assessment History Unit) :=
  ∃ k, a.history.direction.order a.cut.day = .ok k ∧
    settlement.admissible {(assessment a) with history := {(assessment a).history with order := k}}

theorem exists_iff_feasible (a : Assessment History Unit) (h : valid a) :
    (∃ o, Witness a o) ↔ feasible a := by
  constructor
  · rintro ⟨o,w⟩
    obtain ⟨k,order,shared⟩ := w.1
    have allowed := shared.1.1
    exact ⟨k,order,h.1,feasible_of_allows allowed⟩
  · rintro ⟨k,order,ok⟩
    obtain ⟨⟨shares,out⟩,shared,_⟩ := combined_covers_payment _ ok
    have read := (report_iff_witness (assessment a) a.history.direction h.1 shares out).mpr
      ⟨k,order,shared⟩
    cases run : book a with
    | error err => simp [book,read,Except.map] at run
    | ok o => exact ⟨o,(book_exact a h o).mp run⟩

theorem unique (a : Assessment History Unit) (h : valid a) (x y : Outcome)
    (wx : Witness a x) (wy : Witness a y) : x = y :=
  Except.ok.inj (((book_exact a h x).mpr wx).symm.trans ((book_exact a h y).mpr wy))

private def sample (cash : Nat) : Assessment History Unit :=
  let debts : Side → Debt
    | .first => ⟨4,6,30,0⟩
    | .second => ⟨2,3,15,0⟩
  let priorities : Side → Priority
    | .first => statutory
    | .second => ⟨.principal,.useInterest,.costs,by decide⟩
  ⟨⟨debts,priorities,⟨cash,3⟩,⟨8,0⟩,⟨.dated 5 5,.unsecured,.unsecured,fun _ => false,.absent⟩⟩,
    ⟨8,0⟩,⟨9,0⟩,()⟩

theorem split_examples :
    let read := fun n => (book (sample n)).map fun o =>
      (o.shares,o.remaining .first,o.remaining .second,o.accounts .unapplied,o.debit)
    read 30 = .ok (⟨20,10⟩,⟨0,0,20,0⟩,⟨2,3,5,0⟩,0,33) ∧
    read 70 = .ok (⟨40,20⟩,⟨0,0,0,0⟩,⟨0,0,0,0⟩,10,73) ∧
    read 1 = .error .fractionalUnit := by
  exact ⟨rfl,rfl,rfl⟩

end Obligations.Audit.SplitTransferParagraphs
