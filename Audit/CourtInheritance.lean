import Obligations.StatutoryDebtAccount

/-! Ретроспективная проверка по российским судебным актам. Единица — копейка.
Запуск на версии faf45cdb38a4a72be2204de90b7d8ea7b9fe55a5:
lake env lean --run Audit/CourtInheritance.lean
Ссылки, происхождение величин и ограничения по каждому делу — в CourtInheritance.md.
Расписание условно: для проверки предела сохраняется порядок возникновения долга,
смерти, принятия, платежей и предъявления требования. Отдельные периоды процентов
и календарная давность автоматически из таких дат не выводятся. -/

namespace CourtInheritance
open Obligations StatutoryDebt
open ClaimTransfer.Statutory (Evidence)

private def time (index : Nat) : Surety.Moment := ⟨index, 0⟩
private def established (answer : Bool) := Evidence.decided answer (time 3)

structure Person where
  label : String
  accepted : Option Bool
  value : Option Nat
  otherDebtsPaid : Nat := 0
  thisDebtPaid : Nat := 0

structure Input where
  label : String
  amount : Option Nat
  estateKnown : Option Bool
  people : List Person
  -- Имя наследника, заявившего давность, только когда весь отдельно взятый
  -- долг уже просрочен за пределами срока. Это не вычисляет сам срок.
  barredOnPlea : List String := []

private def evidence (x : Option Bool) := x.elim Evidence.pending established

private def makeCase (i : Input) (amount : Nat) : Case String String String := {
  ref := ⟨"основание", "долг", "наследство", "умерший", "кредитор", time 2⟩
  debt := {
    contract := "основание", claim := ⟨"долг", "умерший", "кредитор", "копейка", amount, true, .ordinary⟩
    exercise := {maturity := .fixed ⟨1, 1, by decide⟩,
                 firstDayTimeBarred := if i.barredOnPlea.isEmpty then none else some 4}
    time := time 1, through := time 6}
  ground := .inheritance (established true) (established true) (evidence i.estateKnown)
    (i.people.map fun h => ⟨h.label, evidence h.accepted, h.value⟩)
  establishedThrough := time 6
  journal := (i.people.filter (·.thisDebtPaid > 0)).map fun h =>
    ⟨"долг", "платёж-" ++ h.label, time 4,
     .external ⟨h.label, "кредитор", "копейка", h.thisDebtPaid, .principal⟩⟩
  otherEstatePayments := (i.people.filter (·.otherDebtsPaid > 0)).map fun h =>
    ⟨"наследство", "другие долги-" ++ h.label, time 4, (h.label, h.otherDebtsPaid)⟩
  pleas := i.barredOnPlea.map fun who => ⟨"долг", "кредитор", who, time 5⟩
}

private def stageText : Stage → String
  | .passed => "passed" | .estate => "estate" | .original => "original"
  | .personalDutyEnded => "personalDutyEnded" | .awaitingConsent => "awaitingConsent"
  | .sameEntity => "sameEntity"

private def issueText : Issue → String
  | .valuation => "valuation" | .identifySuccessor => "identifySuccessor"
  | .evidence => "evidence" | .capacity => "capacity" | .incomplete => "incomplete"
  | .scope => "scope" | .chronology => "chronology" | .wrongDebt => "wrongDebt"
  | .wrongPayment => "wrongPayment" | .ledger _ => "ledger"

private def runCase (i : Input) : String := Id.run do
  -- atTime устанавливает переход независимо от суммы. Подстановка 0 здесь
  -- нужна только для типа записи; balance вызывается лишь при известной сумме.
  let c := makeCase i (i.amount.getD 0)
  let stage := match c.atTime (time 6) (time 6) with
    | .ok o => stageText o.stage
    | .error e => "error:" ++ issueText e
  let some _ := i.amount | return i.label ++ " | " ++ stage ++ " | no-input-amount"
  let fields := match c.balance (time 6) (time 6) (fun _ n => n) with
    | .error e => "error:" ++ issueText e
    | .ok b =>
      let claims := b.claims.map fun o =>
        match o.content with
        | .perform n => o.debtor ++ "=" ++ toString n
        | .refrain _ => o.debtor ++ "=refrain"
      "limit=" ++ (b.recoverable.map toString).getD "unknown" ++ "; claims=[" ++ String.intercalate "," claims ++ "]"
  return i.label ++ " | " ++ stage ++ " | " ++ fields

/-- По формуле индивидуального предела из модели общий максимум двух наследников
зависит только от суммы оставшихся пределов. -/
private theorem twoLimits (debt left right : Nat) :
    min debt ((Surety.Heir.mk 1 left 0).available debt + (Surety.Heir.mk 2 right 0).available debt) =
      min debt (left + right) := by
  simp only [Surety.Heir.available, Nat.sub_zero, Nat.min_def]
  repeat' first | omega | split

private def holder (label : String) (value : Option Nat) : Person :=
  {label, accepted := some true, value}

private def row (label : String) (amount : Nat) (people : List Person) : Input :=
  {label, amount := some amount, estateKnown := some true, people}

def inputs : List Input := [
  -- O1: компоненты до смерти, автомобиль по рыночной оценке и деньги.
  row "O1" (94982488 + 2849270 + 1576554)
    [holder "сын" (some 70402990), holder "мать" (some 70402990)],
  -- O2: отсутствие рыночной оценки; затем проверка по кадастровому ориентиру.
  row "O2:market" 3868440 [holder "сын" none],
  row "O2:cadastral" (3294910 + 573530) [holder "сын" (some 33618079)],
  -- O3: исходный текст не даёт индивидуальных пределов. Дополнительный
  -- сценарий проверяет общую сумму даже при вычете всего ранее присуждённого.
  row "O3:individual" 15006997 [holder "А" none, holder "Б" none],
  row "O3:pooled" (13767549 + 1239448)
    [holder "А" (some 0), holder "Б" (some (164512680 - 7986428 - 252032))],
  -- A1: о фактическом принятии названным гражданином сведений недостаточно.
  {label := "A1", amount := some 6165413, estateKnown := none,
   people := [{label := "ответчик", accepted := none, value := none}]},
  -- A2: только сценарий по расчету банка, без нерасшифрованных платежей сына.
  row "A2:bank" (6398596 + 142199) [holder "сын" (some 51689470)],
  -- A3: одних денег на счетах достаточно для проверки всего заявленного остатка.
  row "A3:cash" (26427386 + 901788) [holder "бабушка" (some 48807058)],
  -- A4: оценка четырех равных долей округлена вниз до копейки.
  row "A4:shares" (5529404 + 874072)
    (["мать","дочь1","дочь2","дочь3"].map fun name => holder name (some (452321362 / 4))),
  -- A5: уже основной долг превышает стоимость всех четырех остатков на счетах.
  row "A5:principal" 13900481 [holder "А" (some 1130470), holder "Б" (some 1130470)],
  -- B1: основной долг сам по себе превышает денежные средства. Получателем
  -- выморочных вкладов на входе указан публичный правопреемник.
  row "B1:principal" 26758393 [holder "РФ" (some (35503 + 7484 + 2000 + 4426352))],
  -- B2: верхний предел до применения давности и правил о санкциях.
  row "B2:before-defences" 14354655
    [holder "сын" (some (9300000 * 2)), {label := "дочь", accepted := some false, value := none}],
  -- B3: по дому нет публичной цифры, ранее присужденная сумма не является
  -- доказанным платежом по иному кредиту.
  row "B3:Sber" 41222625 [holder "муниципалитет" none, holder "РФ" (some 215457)],
  -- B4: в деле оценена только денежная часть, заданные 1/2 доли включают
  -- также квартиру и автомобиль. Нельзя подменить общий предел вкладами.
  row "B4" (10281534 + 1539479) [holder "А" none, holder "Б" none]
]

def run : IO Unit := inputs.forM fun i => do
  let result := runCase i
  -- Для неизвестных долей предсказывается только общий предел.
  if i.label == "O3:pooled" then
    IO.println ((result.splitOn ";").head! ++ "; individual shares unknown")
  else
    IO.println result
end CourtInheritance

def main : IO Unit := CourtInheritance.run
