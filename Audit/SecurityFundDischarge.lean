import Audit.SecurityFundConsistency
import Audit.PaymentDischargeConsistency

namespace Obligations.Audit.SecurityFundDischarge
open SecurityPayment SecurityFundConsistency PaymentDischargeConsistency Consistency

variable [DecidableEq K] [DecidableEq P]

/-- Проекция денежного зачёта на исполнение одного долга. Вторая
ячейка пуста. Учитывается лишь действительно зачтённая часть фонда. -/
def draw (e : SecurityFundConsistency.Entry K P) :=
  if eligibleDebt e.terms e.debt.debt then min e.state.fund.held (min e.maximum e.debt.remaining) else 0

def payment (a : Assessment (SecurityFundConsistency.Entry K P) Unit) : Assessment PaymentConsistency.History Unit :=
  ⟨⟨⟨a.history.debt.remaining,0⟩,draw a.history,.only .first⟩,a.cut,a.knownThrough,()⟩

/-- Предметная связь гл. 3 §§ 27–28 и гл. 6 § 2. Отложенная часть
остаётся в полном остатке даже при исчерпании созревшей части. -/
def agrees (e : SecurityFundConsistency.Entry K P) (next : State K P) (out : Account → Nat) :=
  ∃ d, next.debts.lookup e.id = some d ∧
    d.remaining = out (.debt .first) ∧ out .unapplied = 0 ∧
    d.outstanding - d.remaining = e.debt.outstanding - e.debt.remaining ∧
    next.fund.held + draw e = e.state.fund.held ∧
    next.fund.used = e.state.fund.used + draw e ∧ next.refund e.terms = e.state.refund e.terms

private def paired := Composition.model (SecurityFundConsistency.model (K := K) (P := P))
  settlement Projection.identity ⟨fun e => ⟨⟨e.debt.remaining,0⟩,draw e,.only .first⟩,id⟩
  (fun a => agrees a.history)

private theorem paired_realizable : JointlyRealizable (paired (K := K) (P := P)) := by
  intro a valid
  obtain ⟨next,w⟩ := credit_realizable a valid.1
  obtain ⟨d,found,due,full,held,used,refund⟩ := w.1
  obtain ⟨⟨shares,out⟩,both,link⟩ := combined_covers_payment (payment a) valid.2
  obtain ⟨alloc,settled,_⟩ := (Composition.witness_iff ..).mp both
  have cap : draw a.history ≤ a.history.debt.remaining := by
    unfold draw
    split <;> omega
  have first := link.1 PaymentAllocation.Side.first
  have cash := link.2
  have allocated := alloc.1.2.2.1
  have second := alloc.1.2.2.2
  change shares.second = 0 at second
  change shares.total = min (draw a.history) a.history.debt.remaining at allocated
  rw [Nat.min_eq_left cap] at allocated
  change out (.debt .first) + shares.first = a.history.debt.remaining at first
  change out .unapplied + shares.total = draw a.history at cash
  change d.remaining + draw a.history = a.history.debt.remaining at due
  change d.outstanding + draw a.history = a.history.debt.outstanding at full
  refine ⟨(next,out),(Composition.witness_iff ..).mpr ⟨w,settled,d,found,?_,?_,?_,held,used,refund⟩⟩
  all_goals simp only [PaymentAllocation.Amounts.total] at allocated cash ⊢ <;> dsimp only at * <;> omega

/-- В денежной проекции проверяется вид выбранного требования. Основание
для конкретного распоряжения фондом устанавливается до этой проводки. -/
def dischargeModel := { paired (K := K) (P := P) with
  admissible := fun (a : Assessment (SecurityFundConsistency.Entry K P) Unit) => (SecurityFundConsistency.model.admissible a ∧
    a.knownThrough.before a.cut = false) ∧ ∃ c : K, a.history.debt.debt.asset = Asset.money c }

theorem jointly_realizable : JointlyRealizable (dischargeModel (K := K) (P := P)) := by
  intro a valid
  apply paired_realizable a
  refine ⟨valid.1.1,valid.1.2,?_,?_⟩
  · change min _ a.history.debt.remaining ≤ a.history.debt.remaining + 0
    omega
  · exact Nat.min_le_right ..

private def scheduled : Assessment (SecurityFundConsistency.Entry Nat Nat) Unit :=
  let d : DebtAccount Nat Nat := { debt := ⟨7,1,2,.money 3,40,.scheduledPayment 60⟩ }
  let t : Terms Nat Nat := { id := 4, giver := 1, holder := 2, asset := .money 3, starts := ⟨0,0⟩, initial := 80, rules := [] }
  ⟨⟨{fund := {received := 80,held := 80}, debts := [(7,d)]},t,7,d,80⟩,⟨1,0⟩,⟨1,0⟩,()⟩

example : ∃ o, Composition.Witness dischargeModel scheduled o ∧ o.2 (.debt .first) = 0 ∧
    o.1.fund.held = 40 ∧ ∃ d, o.1.debts.lookup 7 = some d ∧ d.outstanding = 60 := by
  obtain ⟨o,w⟩ := jointly_realizable scheduled ⟨⟨⟨by decide,rfl,by decide⟩,rfl⟩,3,rfl⟩
  have link := w.1.2.2
  obtain ⟨d,found,due,_,deferred,held,_,_⟩ := link
  have posted : o.1 = scheduled.history.state.applyCredit scheduled.history.terms 7 80 :=
    (w.2 (.inl ()) (.inl ()) (.inl (.posted _)) rfl).symm
  rw [posted] at found
  have full : d.outstanding = 60 := by
    have lookup : (scheduled.history.state.applyCredit scheduled.history.terms 7 80).debts.lookup 7 =
        some {scheduled.history.debt with fromFund := 40} := rfl
    cases Option.some.inj (found.symm.trans lookup)
    rfl
  change d.outstanding - d.remaining = 60 at deferred
  exact ⟨o,w,by omega,by rw [posted]; rfl,d,posted ▸ found,full⟩

end Obligations.Audit.SecurityFundDischarge
