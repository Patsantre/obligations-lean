import Obligations.CoSurety
import Audit.RecourseAllocation

namespace Obligations.Audit.CoSuretyAllocation
open Surety PluralObligation
open SolidaryPaymentHistory (other pair_sum)

/-- Сальдо в пользу каждого из двух сопоручителей при заданном окончательном
распределении их совокупных расходов. Доля платежа должника в базу не входит. -/
def net {face : Nat} (a : JointAccount (JointCoverage.whole (n := 2) (face := face)))
    (shares : Division 2 (sumMembers 2 a.outlay)) (i : Fin 2) :=
  a.outlay i - shares.amount i

/-- Нулевой остаток перед кредитором и полная разбивка расходов определяют
единственное сальдо без встречных переводов в обе стороны. -/
theorem settlement_unique {face : Nat} (a : JointAccount (JointCoverage.whole (n := 2) (face := face)))
    (shares : Division 2 (sumMembers 2 a.outlay)) (closed : a.external.remaining = 0)
    (parties : Parties P 2) (debtor : P) :
    (∀ i, a.creditorClaims parties debtor i = (none,none)) ∧
    ∀ transfers : Fin 2 → Nat,
      (∀ i, a.outlay i + transfers (other i) = shares.amount i + transfers i ∧
        (transfers i = 0 ∨ transfers (other i) = 0)) ↔ transfers = net a shares := by
  constructor
  · intro i
    simp [JointAccount.creditorClaims,Account.claimAmount,JointCoverage.external,closed,Money.paymentDuty]
  · intro transfers
    constructor
    · intro admissible
      funext i
      obtain ⟨eq,zero⟩ := admissible i
      unfold net
      omega
    · rintro rfl i
      have total := (pair_sum a.outlay i).trans (shares.covers.symm.trans (pair_sum shares.amount i).symm)
      unfold net
      omega

/-- Если окончательные доли совсем не установлены, допустимые разбивки
совокупных расходов реализуют каждую сумму от нуля до выплаты участника. -/
theorem attainable_without_division {face : Nat}
    (a : JointAccount (JointCoverage.whole (n := 2) (face := face))) (i : Fin 2) (value : Nat) :
    (∃ shares : Division 2 (sumMembers 2 a.outlay), net a shares i = value) ↔ value ≤ a.outlay i := by
  constructor
  · rintro ⟨shares,h⟩
    rw [← h]
    exact Nat.sub_le _ _
  · intro bound
    let amount := fun j => if j = i then a.outlay i - value else a.outlay j + value
    have covers : sumMembers 2 amount = sumMembers 2 a.outlay := by
      rw [← pair_sum amount i,← pair_sum a.outlay i]
      simp [amount,SolidaryPaymentHistory.PartialRecourse.other_distinct]
      omega
    refine ⟨⟨amount,covers⟩,?_⟩
    simp [net,amount]
    omega

/-- Обязательство по принятому распределению относится к паре поручителей.
Учитываются суммы, уже полученные именно от другого участника по этому сальдо. -/
def remainingClaim {face : Nat} (a : JointAccount (JointCoverage.whole (n := 2) (face := face)))
    (shares : Division 2 (sumMembers 2 a.outlay)) (p : Parties P 2)
    (i : Fin 2) (received : Nat) : Except String (Option (Obligation P Nat)) :=
  if a.external.remaining = 0 then
    .ok (Money.paymentDuty (p.member (other i)) (p.member i) id (net a shares i - received))
  else .error "Требуется полное удовлетворение кредитора"

/-- На области исходного расчёта (один плативший, точное деление) отдельная
реконструкция совпадает с ним при тех же пропорциях конечных расходов. -/
theorem agrees_with_single_payer {face : Nat}
    (a : JointAccount (JointCoverage.whole (n := 2) (face := face)))
    (weights : Division 2 face) (shares : Division 2 (sumMembers 2 a.outlay))
    (p : Parties P 2) (i : Fin 2) (received : Nat)
    (closed : a.external.remaining = 0) (positive : a.outlay i ≠ 0)
    (sole : sumMembers 2 a.outlay = a.outlay i)
    (exactShare : a.outlay i * weights.amount (other i) % face = 0)
    (agreed : shares.amount (other i) = a.outlay i * weights.amount (other i) / face) :
    remainingClaim a shares p i received = a.contribution weights p i (other i) received := by
  have pair := (pair_sum shares.amount i).trans (shares.covers.trans sole)
  have cross := Ne.symm (SolidaryPaymentHistory.PartialRecourse.other_distinct i)
  unfold JointAccount.contribution
  change _ = (do
    if a.external.remaining != 0 then throw _
    if i = other i || a.outlay i = 0 then return none
    if sumMembers 2 a.outlay != a.outlay i then throw _
    if a.outlay i * weights.amount (other i) % face != 0 then throw _
    return Money.paymentDuty (p.member (other i)) (p.member i) id
      (a.outlay i * weights.amount (other i) / face - received))
  have amount : net a shares i = a.outlay i * weights.amount (other i) / face := by unfold net; omega
  simp [remainingClaim,closed,cross,positive,sole,exactShare,amount]
  rfl

/-- В строке учитывается сумма к возмещению поручителю, в столбце —
сумма, которую обязан внести другой поручитель по заданной разбивке. -/
abbrev Settlement {n face : Nat} (a : JointAccount (JointCoverage.whole (n := n) (face := face)))
    (shares : Division n (sumMembers n a.outlay)) :=
  RecourseAllocation.Allocation (fun i => a.outlay i - shares.amount i) (fun j => shares.amount j - a.outlay j)

private theorem balanced {n face : Nat} (a : JointAccount (JointCoverage.whole (n := n) (face := face)))
    (shares : Division n (sumMembers n a.outlay)) :
    sumMembers n (fun i => a.outlay i - shares.amount i) = sumMembers n (fun j => shares.amount j - a.outlay j) := by
  have eq := SolidaryPaymentHistory.share_differences a.outlay shares.amount
  rw [shares.covers] at eq
  omega

theorem settlements_after_closure {n face : Nat}
    (a : JointAccount (JointCoverage.whole (n := n) (face := face)))
    (shares : Division n (sumMembers n a.outlay)) (closed : a.external.remaining = 0)
    (parties : Parties P n) (debtor : P) :
    (∀ i, a.creditorClaims parties debtor i = (none,none)) ∧ Nonempty (Settlement a shares) ∧
      ∀ p : Settlement a shares, sumMembers n p.spare = 0 ∧ ∀ i, p.amount i i = 0 := by
  refine ⟨?_,RecourseAllocation.allocation_exists _ _ (Nat.le_of_eq (balanced a shares)),?_⟩
  · intro i
    simp [JointAccount.creditorClaims,Account.claimAmount,JointCoverage.external,closed,Money.paymentDuty]
  · intro p
    have totals := p.remaining
    rw [balanced a shares] at totals
    refine ⟨by omega,?_⟩
    intro i
    obtain ⟨row,col,_⟩ := p.cell_bounds i i
    change p.amount i i ≤ a.outlay i - shares.amount i at row
    change p.amount i i ≤ shares.amount i - a.outlay i at col
    omega

theorem pair_amounts {n face : Nat} (a : JointAccount (JointCoverage.whole (n := n) (face := face)))
    (shares : Division n (sumMembers n a.outlay)) (i j : Fin n) (amount : Nat) :
    let bounds := RecourseAllocation.cellRange (fun k => a.outlay k - shares.amount k)
      (fun k => shares.amount k - a.outlay k) i j
    (∃ p : Settlement a shares, p.amount i j = amount) ↔ bounds.low ≤ amount ∧ amount ≤ bounds.high :=
  RecourseAllocation.range_exact _ _ (Nat.le_of_eq (balanced a shares)) i j amount

private theorem three_indices (i : Fin 3) : i = 0 ∨ i = 1 ∨ i = 2 := by
  have h := i.isLt
  have v : i.val = 0 ∨ i.val = 1 ∨ i.val = 2 := by omega
  rcases v with v | v | v
  · exact Or.inl (Fin.ext v)
  · exact Or.inr (Or.inl (Fin.ext v))
  · exact Or.inr (Or.inr (Fin.ext v))

/-- Среди трёх сопоручителей хотя бы с одной стороны расчёта только один
участник с ненулевой суммой. Каждая пара поэтому определена однозначно. -/
theorem three_pair_forced {face : Nat} (a : JointAccount (JointCoverage.whole (n := 3) (face := face)))
    (shares : Division 3 (sumMembers 3 a.outlay)) (p : Settlement a shares) (i j : Fin 3) :
    p.amount i j = min (a.outlay i - shares.amount i) (shares.amount j - a.outlay j) := by
  have bounds := (pair_amounts a shares i j (p.amount i j)).mp ⟨p,rfl⟩
  rw [RecourseAllocation.lower_from_total] at bounds
  let cap := fun k => shares.amount k - a.outlay k
  change _ - (cap 0 + (cap 1 + (cap 2 + 0)) - cap j) ≤ _ ∧ _ ≤ min _ _ at bounds
  have totals := shares.covers
  change shares.amount 0 + (shares.amount 1 + (shares.amount 2 + 0)) =
    a.outlay 0 + (a.outlay 1 + (a.outlay 2 + 0)) at totals
  dsimp [cap,RecourseAllocation.cellRange] at bounds
  rcases three_indices i with rfl | rfl | rfl <;>
    rcases three_indices j with rfl | rfl | rfl <;> omega

private def four :=
  let initial := JointAccount.start (JointCoverage.whole (n := 4) (face := 100))
  ((initial.post (.debtor 0) 20).post (.surety 0) 40).post (.surety 1) 40

/-- При равных конечных долях по 20 выплаты должника 20 и двух поручителей
по 40 оставляют свободу выбора адресата. Одна строка ограничена 20. -/
theorem four_sureties (amount : Nat) :
    let shares : Division 4 (sumMembers 4 four.outlay) := Division.equal 4 20
    four.external.remaining = 0 ∧
      ((∃ p : Settlement four shares, p.amount 0 2 = amount) ↔ amount ≤ 20) ∧
      ¬ ∃ p : Settlement four shares, p.amount 0 2 = 20 ∧ p.amount 0 3 = 20 := by
  intro shares
  refine ⟨rfl,(pair_amounts four shares 0 2 amount).trans ?_,?_⟩
  · change (0 ≤ amount ∧ amount ≤ 20) ↔ amount ≤ 20
    omega
  · rintro ⟨p,h₂,h₃⟩
    have row := p.rows 0
    change p.amount 0 0 + (p.amount 0 1 + (p.amount 0 2 + (p.amount 0 3 + 0))) = 20 at row
    omega

private def people : Parties Nat 2 :=
  ⟨by decide,Fin.val,fun _ _ h => Fin.ext h,2,fun i => Nat.ne_of_lt i.isLt⟩

private def paid :=
  let initial := JointAccount.start (JointCoverage.whole (n := 2) (face := 100))
  ((initial.post (.debtor 1) 20).post (.surety 0) 60).post (.surety 1) 20

/-- На одной истории заданные доли 40/40 и 60/20 дают разные внутренние
требования при одном внешнем остатке. Во втором случае расходов к переносу нет. -/
theorem two_divisions_one_history :
    let equalShares : Division 2 (sumMembers 2 paid.outlay) := Division.equal 2 40
    let actual : Division 2 (sumMembers 2 paid.outlay) := ⟨paid.outlay,rfl⟩
    paid.external.remaining = 0 ∧ paid.outlay 0 = 60 ∧ paid.outlay 1 = 20 ∧
      remainingClaim paid equalShares people 0 0 = .ok (some ⟨1,0,.perform 20⟩) ∧
      remainingClaim paid equalShares people 1 0 = .ok none ∧
      remainingClaim paid equalShares people 0 7 = .ok (some ⟨1,0,.perform 13⟩) ∧
      remainingClaim paid actual people 0 0 = .ok none := by
  repeat' first | apply And.intro | rfl

end Obligations.Audit.CoSuretyAllocation
