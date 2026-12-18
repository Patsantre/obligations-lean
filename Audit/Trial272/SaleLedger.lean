import Audit.Trial272.Persons
import Audit.Trial272.Currency
import Audit.Trial272.SuretyScope
import Audit.Trial272.Interest
import Audit.Trial272.ProofOfPayment

/-!
Общий расчёт по цене вещи. Гл. 1 § 3, гл. 2 §§ 11, 16, гл. 3 § 8,
гл. 5 § 4 и гл. 6 § 2. Суммы в рублях, валютное требование в копейках.
Договор 1, долг 2 и лица 4 и 5 из Interest.debt и Interest.report. Вещи дан номер 7.
В книге нет такого числового примера. Порядок и единицы расчёта заданы здесь.
-/
namespace Obligations.Audit.Trial272.SaleLedger
open PaymentAllocation
set_option maxHeartbeats 6000000
set_option maxRecDepth 12288

def sale : Sale Nat Nat := ⟨5,4,7,10000⟩
def schedule := Security.Installments.ofSale sale 2 1 [⟨2,10000⟩] [] rfl
def price : Sale Nat Nat CurrencyClause.Price :=
  ⟨sale.seller,sale.buyer,sale.item,⟨100*sale.price,.rubles⟩⟩

def key := "Договор 1 · цена 2 · товар 7 · должник 4 · кредитор 5 · поручитель 6"
def casesFor : List Record := [
  [5000,2,0,2,6000,1,20,10], [0,2,0,2,6000,1,20,10],
  [10000,2,0,2,6000,1,20,10], [5000,8,0,2,6000,1,20,10],
  [5000,2,1,2,6000,1,20,10], [5000,2,0,8,6000,1,20,10],
  [5000,2,0,2,6000,0,20,10], [5000,2,0,2,4000,1,20,10],
  [5000,2,0,2,6000,1,160,10], [5000,2,0,2,6000,1,20,80],
  [5000,2,0,2,6000,1,20,200], [5000,2,0,2,6000,1,0,0],
  [4900,2,0,2,6000,1,20,10], [5000,2,1,2,5000,1,20,10]]
def inputs := casesFor.map fun h => hearing key h 4 4 0

def rubles : Option (Obligation Nat (SaleAct Nat)) → Option Nat
  | none => some 0
  | some ⟨4,5,.perform (.pay n)⟩ => some n
  | _ => none

def kopecks : Option (Obligation Nat CurrencyPayment.Amount) → Option Nat
  | none => some 0
  | some ⟨4,5,.perform ⟨.rubles,n⟩⟩ => some n
  | _ => none

def result (ev : Input) : Option Record := do
  let [amount,tag,under,secured,cap,allParts,i,y] := ev.history.2 | none
  let rep := BookParties.purchase sale (by decide)
  let duty := rep.duty .customer
  let proper := Persons.inquiry duty 5 4 (.perform (.pay sale.price))
  let rs : List (Surety.Receipt Nat) :=
    if amount == 0 then [] else [⟨tag,3,.principal,amount,if on under then some 100 else none⟩]
  let d := ev.cut.day
  let credit := Surety.received rs d (fun r => r.debt == schedule.id && r.part == .principal)
  let order : Order := .only .first
  let paid ← (order.credit ⟨sale.price,0⟩ credit).toOption
  let remaining := Money.remainingClaim sale.payment SaleAct.pay
    ⟨sale.price,paid.shares.first⟩ rfl (.credited paid.withinFirst)
  let money ← rubles remaining
  let account := Surety.postedInstallments schedule rs
  let outstanding := (account.position d).balance
  let nominal ← (BookMedium.request price (Currency.rates false) .rubles (100*outstanding) d).toOption
  let cents ← kopecks nominal
  let incident := Interest.ledger account 3
  let report := Interest.report 220 i y
  if incident.ref != report.ref then none
  let award ← (incident.claims report ev.cut ev.knownThrough).toOption
  let interest ← award.interest.toOption
  let rest ← award.damages.toOption
  -- Проценты и убытки уже очищены от своих платежей. В rs только основной долг.
  let claim := Surety.loanDebt schedule .binding {} d rs
    {interest,compensation := ⟨0,rest⟩}
  let agreement : Surety.Terms Nat Nat := {
    id := 100,debtor := duty.debtor,creditor := duty.creditor,surety := 6,
    formation := .writtenAgreement,scope := .specified secured,effectiveFrom := 1,
    totalPaymentLimit := some cap,covers := fun p => p == .principal || on allParts}
  let available := (agreement.remainingLimit d rs).getD 0
  let cover ← (agreement.amount d [claim] rs).toOption
  return [bit proper,duty.debtor,duty.creditor,credit,money,cents,claim.overduePrincipal,
    outstanding,award.accrued.amount,interest,rest,available,cover,outstanding+interest+rest]

def actual (ev : Input) : Outcomes := (result ev).toList

def independent (ev : Input) : Outcomes :=
  match ev.history.2 with
  | [x,id,payer,which,limit,includeLoss,i,y] =>
    let paid := if id == 2 then x else 0
    let debt := 10000-paid
    let accrued := 100 + debt/100
    let total := 220-i-y
    let percent := min total (accrued-i)
    let unused := limit-x*payer
    let guaranteed := if which == 2 then min unused (debt+total*includeLoss) else 0
    one [1,4,5,paid,debt,100*debt,debt,debt,accrued,percent,total-percent,
      unused,guaranteed,debt+total]
  | _ => []

def consistency (_ : Input) : Record → Bool
  | [proper,debtor,creditor,paid,money,cents,overdue,debt,accrued,interest,loss,room,cover,due] =>
    proper == 1 && debtor == 4 && creditor == 5 && money+paid == 10000 &&
    cents == 100*money && money == overdue && debt == overdue && interest ≤ accrued &&
    accrued*100 == debt+10000 && cover ≤ room && cover ≤ due && due == debt+interest+loss
  | _ => false

def trial : Trial := ⟨key,inputs,14,actual,independent,consistency⟩

theorem checked : trial.Checked := by
  refine ⟨by decide,⟨?_,?_⟩⟩
  · intro h; cases h
  · rfl

theorem verified : trial.Verified := trial.verify checked

/-- Повторный расчёт из тех же исходных данных по гл. 5 § 4.
Номер поручительства, предел и состав покрытия не меняют само требование. -/
def sameInterestCase (ev : Input) : Input :=
  match ev.history.2 with
  | [x,id,_,_,_,_,i,y] =>
    {ev with history := (Interest.P215.docketKey,[if id == 2 then x else 0,i,y])}
  | _ => ev

def interestColumns (z : Record) : Record :=
  [z.getD 8 0,z.getD 9 0,z.getD 10 0,z.getD 7 0]

theorem same_claim (ev : Input) (h : ev ∈ inputs) :
    (actual ev).map interestColumns = Interest.P215.actual (sameInterestCase ev) := by
  have eq : actual ev = independent ev := (trial.results checked ev h).2.2.1
  rw [eq]
  have ok : inputs.all (fun e =>
    (independent e).map interestColumns == Interest.P215.actual (sameInterestCase e)) = true := by rfl
  exact (beq_iff_eq _ _).mp (List.all_eq_true.mp ok _ h)

/-- Совокупное требование уже включает цену и непогашенные санкции.
Покрытие той же суммы поручителем не увеличивает размер долга. -/
theorem common_bill (ev : Input) (h : ev ∈ inputs) :
    ∃ z, actual ev = one z ∧ independent ev = one z ∧
      Interest.P215.actual (sameInterestCase ev) = one (interestColumns z) ∧
      consistency ev z = true ∧
      ∀ r q n, trial.model.derives ev r q n → trial.model.satisfies z q n := by
  obtain ⟨k,ne,agree,all⟩ := trial.results checked ev h
  have singleton : ∃ z, actual ev = one z := by
    change actual ev ≠ [] at ne
    unfold actual at ne ⊢
    cases e : result ev with
    | none => rw [e] at ne; contradiction
    | some z => exact ⟨z,rfl⟩
  obtain ⟨z,eq⟩ := singleton
  have v : z ∈ trial.applyRules ev := by
    change z ∈ actual ev
    rw [eq]
    exact List.Mem.head _
  refine ⟨z,eq,agree.symm.trans eq,?_,(all _ v).2,(trial.sound checked ev ⟨k,h⟩ z v).2⟩
  rw [← same_claim ev h,eq]
  rfl

end Obligations.Audit.Trial272.SaleLedger
