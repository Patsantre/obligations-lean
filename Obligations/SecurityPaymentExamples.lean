import Obligations.SecurityPaymentInterest
import Obligations.SecurityExamples

namespace Obligations.SecurityPaymentExamples
open SecurityPayment
open Surety (Moment)

private abbrev A := Asset String
private abbrev F := File String String
private abbrev T := Terms String String
private abbrev S := State String String
private abbrev E := Entry String String
private def t (d h : Nat) : Moment := ⟨d,h⟩
private def tenant := "арендатор"
private def landlord := "арендодатель"
private def rub : A := .money "RUB"
private def row (id : String) (day hour : Nat) (e : Event String String) : E := ⟨"ОП",id,t day hour,e⟩
private def transfer (asset : A) (amount : Nat) (purpose : Purpose String) (out := false) :
    Event String String :=
  .receipt ⟨if out then landlord else tenant,if out then tenant else landlord,asset,amount,purpose⟩
private def debt (id : String) (asset : A) (amount : Nat) (basis : Basis) : Debt String String :=
  ⟨id,tenant,landlord,asset,amount,basis⟩
private def rent : Security.Position String String := ⟨"аренда",tenant,landlord,.contract,80000,80000,by decide⟩
private def lease : T := {
  id := "ОП",giver := tenant,holder := landlord,asset := rub,starts := t 1 9,initial := 50000
  rules := [{debt := "ущерб",condition := "повреждение"},
    {debt := "неустойка",condition := "просрочка",mode := .onInstruction}]
  calendar := [(t 8 9,"этап")]
  changes := [("рост риска",.add 10000),("этап",.releaseUpTo 10000)]}
private def damages := row "требование" 5 9 (.arises (debt "ущерб" rub 30000 .loss))
private def funded := row "перевод" 2 12 (transfer rub 50000 .fund)
private def operations : List E := [
  row "старый долг" 0 18 (.arises (.ofPosition rent "RUB")),funded,damages,
  row "осмотр" 5 11 (.fact "повреждение"),row "рост" 6 12 (.fact "рост риска"),
  row "доплата" 7 12 (transfer rub 10000 .fund),row "возврат 1" 9 12 (transfer rub 6000 .giveBack true),
  row "окончание" 10 15 .endCoverage,row "возврат 2" 12 12 (transfer rub 24000 .giveBack true)]
private def rental : F := ⟨lease,operations⟩
private def output (s : S) := (s.fund.held,s.fund.toReturn,s.fund.toContribute,s.fund.used,s.fund.returned)
private def snapshot (f : F) (day : Nat) (hour := 18) := (f.atTime (t day hour)).map output
private def balance (f : F) (id : String) (day : Nat) (hour := 18) :=
  (f.atTime (t day hour)).map fun s => (s.debts.lookup id).map DebtAccount.remaining

example :
    snapshot rental 1 = .ok (0,0,50000,0,0) ∧ snapshot rental 2 = .ok (50000,0,0,0,0) ∧
    balance rental "аренда" 2 = .ok (some 80000) ∧ balance rental "ущерб" 4 = .ok none ∧
    balance rental "ущерб" 5 10 = .ok (some 30000) ∧ balance rental "ущерб" 5 11 = .ok (some 0) ∧
    snapshot rental 5 = .ok (20000,0,0,30000,0) ∧ snapshot rental 6 = .ok (20000,0,10000,30000,0) ∧
    snapshot rental 7 = .ok (30000,0,0,30000,0) ∧ snapshot rental 8 = .ok (20000,10000,0,30000,0) ∧
    snapshot rental 9 = .ok (20000,4000,0,30000,6000) ∧ snapshot rental 10 = .ok (0,24000,0,30000,6000) ∧
    snapshot rental 12 = .ok (0,0,0,30000,30000) ∧ balance rental "аренда" 12 = .ok (some 80000) := by
  repeat' first | apply And.intro | rfl

example :
    let f := {rental with journal := operations.reverse ++ [funded,funded]}
    let conflicting := {rental with journal := operations ++ [{funded with event := transfer rub 1 .fund}]}
    let crossed := {rental with journal := operations ++ [row "другой перевод" 2 12 (transfer rub 500 .fund)]}
    snapshot f 10 = snapshot rental 10 ∧ snapshot conflicting 1 = snapshot rental 1 ∧
    snapshot conflicting 2 = .error .conflictingRecord ∧ snapshot crossed 2 = .error .order ∧
    ((rental.atTime (t 10 18)).map fun s => s.refund lease) =
      .ok (some ⟨landlord,tenant,.perform ⟨rub,24000⟩⟩) ∧
    ((rental.atTime (t 6 15)).map fun s => s.contribution lease) =
      .ok (some ⟨tenant,landlord,.perform ⟨rub,10000⟩⟩) := by repeat' first | apply And.intro | rfl

-- Истёк срок наступления новых оснований. В другом варианте факт своевременный,
-- но сумма убытков установлена позже. В обоих делах выписка полна на дату расчёта.
private def expiring : T := {lease with firstOutside := some (t 10 0),calendar := [],changes := []}
private def otherRent := row "платёж цены" 4 9 (transfer rub 50000 (.pay "аренда"))
example :
    let base : F := ⟨expiring,[row "старый долг" 0 18 (.arises (.ofPosition rent "RUB")),funded]⟩
    let sameTime := {base with journal := base.journal ++ [row "после срока" 10 0 (.fact "повреждение")]}
    let alt := {base with terms := {expiring with onEnd := .applyTo "аренда"}, journal := base.journal ++ [otherRent]}
    let later := {base with journal := base.journal ++ [
      row "осмотр" 9 23 (.fact "повреждение"),{damages with atTime := t 12 9}]}
    snapshot base 9 = .ok (50000,0,0,0,0) ∧ snapshot sameTime 10 = .ok (0,50000,0,0,0) ∧
    snapshot alt 10 = .ok (0,20000,0,30000,0) ∧ balance alt "аренда" 10 = .ok (some 0) ∧
    snapshot later 10 = .ok (50000,0,0,0,0) ∧ snapshot later 12 = .ok (0,20000,0,30000,0) := by
  repeat' first | apply And.intro | rfl

example :
    let p := row "пеня" 3 10 (.arises (debt "неустойка" rub 35000 .penalty))
    let ask := fun who n day => row ("письмо " ++ toString day) day 12 (.instruct who "неустойка" n)
    let terms := {expiring with rules := [{
      debt := "неустойка",condition := "просрочка",mode := .onInstruction
      limit := some 20000}]}
    let f : F := ⟨terms,[funded,p,ask landlord 20000 4,row "случай" 5 10 (.fact "просрочка"),
      ask tenant 35000 6,ask landlord 12000 7,ask landlord 35000 8]⟩
    snapshot f 6 = .ok (50000,0,0,0,0) ∧ snapshot f 7 = .ok (38000,0,0,12000,0) ∧
    snapshot f 8 = .ok (30000,0,0,20000,0) ∧ balance f "неустойка" 8 = .ok (some 15000) ∧
    snapshot f 10 = .ok (0,30000,0,20000,0) := by repeat' first | apply And.intro | rfl

private def calendar (_ : Nat) : InterestForUse.Day := ⟨.common,none,some 3650,none⟩
private def missing (_ : Nat) : InterestForUse.Day := ⟨.common,none,none,none⟩
private def withInterest (base : InterestBase) (cut := DayBalance.opening) : F :=
  {rental with terms := {lease with interest := some ⟨base,cut,1,none⟩}}
example :
    let normal := withInterest .held
    let paid := {normal with journal := operations ++ [row "проценты" 11 12 (transfer rub 60 .interest true)]}
    rental.interestThrough 11 missing = .ok ⟨0,0⟩ ∧ normal.interestThrough 5 calendar = .ok ⟨150,0⟩ ∧
    normal.interestThrough 11 calendar = .ok ⟨260,0⟩ ∧
    (withInterest .held .closing).interestThrough 5 calendar = .ok ⟨170,0⟩ ∧
    (withInterest .untilReturned).interestThrough 11 calendar = .ok ⟨298,0⟩ ∧
    (paid.interestThrough 11 calendar).map InterestBalance.outstanding = .ok 200 ∧
    normal.interestThrough 11 missing = .error (.accrual .rateMissing) ∧
    snapshot normal 11 = .ok (0,24000,0,30000,6000) := by repeat' first | apply And.intro | rfl

private def units (pledged promised : A) (basis : Basis) : F :=
  let terms : T := {expiring with
    asset := pledged,initial := 100
    rules := [{debt := "поставка",condition := "срок передачи"}]}
  ⟨terms,[row "обеспечение" 2 10 (transfer pledged 100 .fund),
    row "долг" 3 9 (.arises (debt "поставка" promised 70 basis)),
    row "основание" 4 11 (.fact "срок передачи")]⟩

example :
    let bonds := units (.bonds "А") (.bonds "А") .delivery
    let rubles := units rub rub .difference1062
    snapshot bonds 4 = .ok (0,30,0,70,0) ∧ snapshot rubles 4 = .ok (0,30,0,70,0) ∧
    snapshot (units (.shares "А") (.shares "А") .delivery) 4 = .ok (0,30,0,70,0) ∧
    snapshot (units (.otherSecurity "серия В") (.otherSecurity "серия В") .delivery) 4 = .ok (0,30,0,70,0) ∧
    snapshot (units (.goods "пшеница 3 класса, кг") (.goods "пшеница 3 класса, кг") .delivery) 4 = .ok (0,30,0,70,0) := by
  repeat' first | apply And.intro | rfl

example :
    let bonds := units (.bonds "А") (.bonds "А") .delivery
    let wrong := units (.bonds "А") (.bonds "Б") .delivery
    ((bonds.atTime (t 4 18)).map fun s => s.refund bonds.terms) =
      .ok (some ⟨landlord,tenant,.perform ⟨.bonds "А",30⟩⟩) ∧
    snapshot wrong 4 = .ok (100,0,0,0,0) ∧ balance wrong "поставка" 4 = .ok (some 70) ∧
    snapshot (units (.shares "А") rub .loss) 4 = .ok (100,0,0,0,0) ∧
    snapshot (units (.individual "картина") (.individual "картина") .delivery) 4 = .error .asset := by
  repeat' first | apply And.intro | rfl


/-- Один эпизод по § 5. Зачётная неустойка покрывает часть доказанных
убытков до обращения к обеспечению. Очерёдность обоих требований задаёт договор. -/
def competing (priority : Bool) : SecurityPayment.File String String :=
  let award := (Penalty.Decision.mk 20000 20000 20000).compensation .offset 35000
  let (penalty,loss) := Debt.ofCompensation "пеня" "ущерб" "RUB" tenant landlord award
  let terms : T := {expiring with
    initial := 25000,priorityAgreed := priority
    rules := [{debt := "пеня",condition := "нарушение"},{debt := "ущерб",condition := "нарушение"}]}
  ⟨terms,[row "взнос" 2 8 (transfer rub 25000 .fund),
    row "неустойка" 3 8 (.arises penalty),row "убытки" 3 9 (.arises loss),
    row "факт" 4 9 (.fact "нарушение"),row "платёж" 5 9 (transfer rub 15000 (.pay "ущерб"))]⟩

example :
    snapshot (competing false) 4 = .error .allocation ∧
    snapshot (competing true) 4 = .ok (0,0,0,25000,0) ∧
    balance (competing true) "пеня" 4 = .ok (some 0) ∧
    balance (competing true) "ущерб" 4 = .ok (some 10000) ∧
    (((competing true).atTime (t 5 18)).map fun s =>
      (s.debts.lookup "ущерб").map fun a => (a.fromFund,a.directlyPaid,a.excessDirect,a.remaining)) =
      .ok (some (5000,10000,5000,0)) := by repeat' first | apply And.intro | rfl

private def resizing : F :=
  let terms : T := {expiring with calendar := [(t 3 8,"снизить"),(t 4 8,"поднять")]
                                  changes := [("снизить",.setRequired 20000),("поднять",.setRequired 35000)]}
  ⟨terms,[row "взнос" 2 12 (transfer rub 30000 .fund),
    row "возврат" 5 8 (transfer rub 10000 .giveBack true),row "пополнение" 5 9 (transfer rub 15000 .fund),
    row "после закрытия" 11 12 (transfer rub 2000 .fund)]⟩

example :
    snapshot resizing 2 = .ok (30000,0,20000,0,0) ∧ snapshot resizing 3 = .ok (20000,10000,0,0,0) ∧
    snapshot resizing 4 = .ok (20000,10000,15000,0,0) ∧ snapshot resizing 5 = .ok (35000,0,0,0,10000) ∧
    snapshot resizing 11 = .ok (0,37000,0,0,10000) ∧
    snapshot {resizing with journal := [row "ранний возврат" 2 8 (transfer rub 1 .giveBack true)]} 2 =
      .error .excessPayment ∧
    snapshot {resizing with journal := [row "чужая валюта" 2 8 (transfer (.money "EUR") 1 .fund)]} 2 =
      .error .wrongTransfer ∧
    snapshot {resizing with journal := [row "другой получатель" 2 8 (.receipt ⟨tenant,"банк",rub,1,.fund⟩)]} 2 =
      .error .wrongTransfer := by repeat' first | apply And.intro | rfl

example :
    let terms := {expiring with calendar := [(t 11 12,"этап")],changes := [("этап",.releaseUpTo 5000)]}
    let f : F := ⟨terms,[funded,row "осмотр" 9 23 (.fact "повреждение"),{damages with atTime := t 12 16}]⟩
    let bonds := units (.bonds "А") (.bonds "А") .delivery
    let interest := {bonds with terms := {bonds.terms with interest := some ⟨.held,.opening,1,none⟩}}
    snapshot f 10 = .ok (50000,0,0,0,0) ∧ snapshot f 11 = .ok (45000,5000,0,0,0) ∧
    snapshot f 12 = .ok (0,20000,0,30000,0) ∧ bonds.interestThrough 4 missing = .ok ⟨0,0⟩ ∧
    interest.interestThrough 4 calendar = .error .basis := by repeat' first | apply And.intro | rfl

/-- Те же стороны и суммы, что в деле о новации аренды в ремонт (§ 1).
Наряду с уже определёнными убытками договор может покрывать и будущие. -/
private def renovation (n : Security.RepairNovation String String) (loss : Nat) : F :=
  let rentRule : Rule String := ⟨"аренда","срок списания",.automatic,none,[]⟩
  let rules := if n.carryDeposit then [rentRule,{debt := "ремонт",condition := "дефект"},
                      {debt := "дальнейшие убытки",condition := "новый дефект"}] else [rentRule]
  let terms : T := {lease with giver := n.tenant,holder := n.landlord,initial := n.deposit,rules,calendar := [],changes := []}
  let old : Debt String String := ⟨"аренда",n.tenant,n.landlord,rub,n.oldRent,.payment⟩
  let damage : Debt String String := ⟨"ремонт",n.tenant,n.landlord,rub,loss,.loss⟩
  ⟨terms,[row "долг" 0 18 (.arises old),row "получено" 2 12 (.receipt ⟨n.tenant,n.landlord,rub,n.deposit,.fund⟩),
    row "новация" n.effectiveOn 9 (.extinguish "аренда"),row "убытки" 18 9 (.arises damage),
    row "осмотр" 18 12 (.fact "дефект"),row "окончание" 20 18 .endCoverage]⟩

example :
    let n := SecurityExamples.repair
    let f := renovation n 30000
    let ended := n.accounts 20 (.endedWithLoss 30000)
    let waived := {n with carryDeposit := false}
    balance f "аренда" 9 = .ok (some n.oldRent) ∧ balance f "аренда" 10 = .ok (some 0) ∧
    snapshot f 10 = .ok ((n.accounts 10 .pending).held,0,0,0,0) ∧
    snapshot f 18 = .ok ((n.accounts 18 (.ongoingWithLoss 30000)).held,0,0,30000,0) ∧
    snapshot f 20 = .ok (0,ended.refundable,0,ended.creditedToLoss,0) ∧
    snapshot (renovation waived 30000) 10 = .ok (0,(waived.accounts 10 .pending).refundable,0,0,0) ∧
    balance (renovation n 65000) "ремонт" 20 = .ok (some 15000) := by repeat' first | apply And.intro | rfl

end Obligations.SecurityPaymentExamples
