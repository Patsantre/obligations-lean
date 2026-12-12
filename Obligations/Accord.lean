import Obligations.Discharge
import Obligations.FacultativeTiming

/-! Сарбаш, гл. 6, § 3, с. 315–316. Отступное при заключении соглашения
и отложенное предоставление по пп. 2–6 постановления Пленума ВС РФ № 6.
В последнем случае здесь рассматривается факультативное обязательство. -/
namespace Obligations.Accord
open Discharge
open Surety (Moment)
open Damages (Issue)
open Subsidiary (Portion)
open ClaimTransfer.Statutory (Evidence)
open ChoiceOfPerformance
variable {Key Party : Type}

inductive Interpretation where | debtorOption | unresolvedAfterInterpretation | creditorElection

/-- При установленном праве кредитора выбрать исполнение применяются
правила выбора из главы 2. При остаточном сомнении выбор замены у должника. -/
def classify (f : Facultative Key) : Interpretation → Sum (Facultative Key) (Alternative Key)
  | .creditorElection => .inr {asTwoAlternatives f with holder := .creditor}
  | .debtorOption | .unresolvedAfterInterpretation => .inl f

inductive Period where
  | agreed (last : Moment)
  /-- При отсутствии договорного срока его разумная длительность в данном
  деле может быть установлена позднее. -/
  | reasonable (assessment : Option (Moment × Evidence))

def Period.within (w : Period) (signed cut asOf : Moment) : Option Bool :=
  if cut.before signed then some false else
  match w with
  | .agreed last => some (!last.before cut)
  | .reasonable evaluation =>
    if cut == signed then some true else do
      let (last,e) ← evaluation
      if e.atTime asOf == some true then some (!last.before cut) else none

inductive Coverage (Key Party : Type) where
  | named (parts : List (Leg Key Party))
  | wholeFamily

inductive TransferRule where | onReceipt | onRegisteredTitle deriving DecidableEq

structure Agreement (Key Party : Type) where
  id : Key
  debt : Target Key Party
  /-- Установленные дополнительные требования именно по данному долгу. -/
  accessories : List (Target Key Party) := []
  substitute : Key
  different : debt.duty ≠ substitute
  signed : Moment
  period : Period
  debtorAssented : Evidence
  creditorAssented : Evidence
  /-- В том числе применимые требования к форме и правам третьих лиц. -/
  lawful : Evidence
  consistentWithNature : Evidence
  coverage : Coverage Key Party := .wholeFamily
  allowsOriginalDemandDuringPeriod : Bool := false
  rule : TransferRule := .onReceipt

def Agreement.choice (a : Agreement Key Party) : Facultative Key := ⟨a.debt.duty,a.substitute,a.different⟩

theorem cannotDemandSubstitute (a : Agreement Key Party) :
    ¬ DemandUnder320_1 a.choice .nothingBegunAtDeadline a.substitute := fun h => a.different h.2.symm

def Agreement.legs (a : Agreement Key Party) : List (Leg Key Party) :=
  match a.coverage with
  | .wholeFamily => (a.debt :: a.accessories).map (fun k => ⟨k,.whole,none⟩)
  | .named parts => parts

private def Agreement.pact (a : Agreement Key Party) : Pact Key Party := {
  id := a.id,left := a.debt.debtor,right := a.debt.creditor,effective := a.signed,
  leftAssented := a.debtorAssented,rightAssented := a.creditorAssented,lawful := a.lawful,
  consistentWithNature := a.consistentWithNature,legs := a.legs}

structure Transfer (Key Party : Type) where
  /-- Действия должника и кредитора либо их надлежащих представителей. -/
  fromParty : Party
  toParty : Party
  item : Key
  offered : Moment
  tendered : Evidence
  conforms : Evidence
  /-- Получение именно в счёт отступного. Указывается момент получения,
  а доказательство может появиться позднее. -/
  received : Option (Moment × Evidence) := none
  titleRegistered : Option (Moment × Evidence) := none
  refused : Option (Moment × Evidence) := none
  /-- Роль отказа в задержке исполнения исходной обязанности (ст. 405). -/
  preventedPerformance : Evidence := .pending

/-- Безналичное отступное. Ключ item обозначает согласованную сумму и валюту.
Проверка получателя, суммы и назначения перевода входит в matched. -/
def bankTransfer [DecidableEq Bank] (w : BankPayment.Wire Bank Place) (payer recipient : Party)
    (item : Key) (offered : Moment) (order : Nat) (matched : Evidence) : Transfer Key Party :=
  {fromParty := payer,toParty := recipient,item,offered,tendered := matched,conforms := matched,
   received := w.performanceDay.map (fun day => (⟨day,order⟩,matched))}

private def Transfer.matches [DecidableEq Key] [DecidableEq Party] (x : Transfer Key Party) (a : Agreement Key Party) :=
  x.fromParty == a.debt.debtor && x.toParty == a.debt.creditor && x.item == a.substitute && !x.offered.before a.signed

private def later (x y : Moment) := if x.before y then y else x

/-- Юридически состоявшееся предоставление. Для передачи недвижимости
в собственность учитываются как получение, так и регистрация перехода. -/
def Transfer.completion (x : Transfer Key Party) (rule : TransferRule) (asOf : Moment) : Option (Moment × Evidence) := do
  let (received,accepted) ← x.received
  match rule with
  | .onReceipt => return (received,accepted)
  | .onRegisteredTitle =>
    let (registered,entry) ← x.titleRegistered
    return (later received registered,finding (Delay.together [accepted.atTime asOf,entry.atTime asOf]) asOf)

theorem noReceiptNoCompletion (x : Transfer Key Party) (h : x.received = none) (rule : TransferRule) (asOf : Moment) :
    x.completion rule asOf = none := by simp [Transfer.completion,h]

private def Agreement.validate [DecidableEq Key] [DecidableEq Party] (a : Agreement Key Party)
    (b : Book Key Party) (asOf : Moment) : Except (Issue Key) Unit := do
  let d ← b.findDuty a.debt
  if a.signed.before d.case.schedule.opens then throw .chronology
  let last : Option Moment := match a.period with
    | .agreed t => some t
    | .reasonable v => v.bind (fun (t,e) => if e.atTime asOf == some true then some t else none)
  if last.any (·.before a.signed) then throw .chronology
  for leg in a.legs do
    if leg.target != a.debt && !a.accessories.contains leg.target then throw .scope
    if leg.target.debtor != a.debt.debtor || leg.target.creditor != a.debt.creditor then throw .scope
  a.pact.validate b (checkOpening := false)

private def Transfer.validate (x : Transfer Key Party) (signed cut : Moment) : Except (Issue Key) Unit := do
  for event in [x.received,x.refused] do
    if event.any (fun e => !cut.before e.1 && e.1.before x.offered) then throw .chronology
  if x.titleRegistered.any (fun e => !cut.before e.1 && e.1.before signed) then throw .chronology

private def Agreement.hasOpenPart [DecidableEq Key] [DecidableEq Party] (a : Agreement Key Party)
    (b : Book Key Party) (when asOf : Moment) : Except (Issue Key) (Option Bool) := do
  let mut known : Option Bool := some false
  for leg in a.legs do
    match b.remaining leg.target when asOf leg.extent with
    | .ok n => if n > 0 then return some true
    | .error (.factNeeded _) => known := none
    | .error err => throw err
  return known

/-- Обязанность принять предложенную замену в момент предложения.
Само предложение исследуется по доказательствам, известным на asOf. -/
def Agreement.mustAccept [DecidableEq Key] [DecidableEq Party] (a : Agreement Key Party) (b : Book Key Party)
    (x : Transfer Key Party) (asOf : Moment) : Except (Issue Key) (Option Bool) := do
  if asOf.before x.offered then throw .chronology
  if !x.matches a then return some false
  a.validate b asOf
  let eligible := Delay.together [a.pact.binding asOf,x.tendered.atTime asOf,x.conforms.atTime asOf,
    a.period.within a.signed x.offered asOf]
  if eligible == some false then return eligible
  return Delay.together [eligible,← a.hasOpenPart b x.offered asOf]

/-- После принятия недвижимости кредитор вправе требовать регистрации,
если должник уклоняется. Для оценки уклонения задаются факт и дата. -/
def Agreement.registrationClaim [DecidableEq Key] [DecidableEq Party] (a : Agreement Key Party) (b : Book Key Party)
    (x : Transfer Key Party) (evasion : Moment × Evidence) (cut asOf : Moment) : Except (Issue Key) (Option Bool) := do
  if asOf.before cut then throw .chronology
  if a.rule != .onRegisteredTitle || !x.matches a || cut.before evasion.1 then return some false
  let some (received,accepted) := x.received | return some false
  if cut.before received || evasion.1.before received then return some false
  a.validate b asOf
  x.validate a.signed cut
  let registered := (x.titleRegistered.filter (fun r => !cut.before r.1)).elim (some false) (fun r => r.2.atTime asOf)
  let eligible := Delay.together [a.pact.binding asOf,x.tendered.atTime asOf,accepted.atTime asOf,
    evasion.2.atTime asOf,registered.map (!·)]
  if eligible == some false then return eligible
  return Delay.together [eligible,← a.hasOpenPart b received asOf]

/-- Добавляет результат на конкретную дату оценки в общую книгу. С ней
можно исследовать несколько соглашений, проценты и долговые документы
на том же срезе. При новых доказательствах срез строится заново. -/
def Agreement.bookAt [DecidableEq Key] [DecidableEq Party] (a : Agreement Key Party) (b : Book Key Party)
    (x : Option (Transfer Key Party)) (cut asOf : Moment) : Except (Issue Key) (Book Key Party) := do
  if asOf.before cut then throw .chronology
  let mut result := b.throughDate cut
  if cut.before a.signed then return result
  a.validate b asOf
  let some x := x | return result
  if !x.matches a || cut.before x.offered then return result
  x.validate a.signed cut
  let mut beforeThis := b
  if let some (stamp,received) := x.completion a.rule asOf then
    if !cut.before stamp then
      let legal := Delay.together [a.lawful.atTime asOf,x.tendered.atTime asOf,received.atTime asOf]
      let mut legs := a.legs
      if a.coverage matches .wholeFamily then
        -- Дополнительное требование может возникнуть между подписанием
        -- соглашения и передачей. Проверяем его наличие на дату передачи.
        legs ← legs.filterM (fun leg => do return !stamp.before (← b.findDuty leg.target).case.schedule.opens)
      let effect := {a.pact with effective := stamp,lawful := finding legal asOf,legs}
      if !legs.isEmpty then
        result := {result with pacts := (effect :: result.pacts).eraseDups}
        beforeThis := {b with pacts := b.pacts.filter (· != effect)}
  let some (refused,proof) := x.refused | return result
  if cut.before refused then return result
  let receiptBeforeRefusal := (x.received.filter (fun r => r.1.before refused)).elim (some false) (fun r => r.2.atTime asOf)
  let proper := finding (Delay.together [receiptBeforeRefusal.map (!·),← a.mustAccept beforeThis x asOf]) asOf
  for leg in a.legs.eraseDups do
    let d ← result.findDuty leg.target
    let c := d.case
    let barrier : Delay.Barrier Key Party := {
      ref := c.schedule.ref,id := leg.entry.getD a.id,actor := leg.target.creditor,receivesAs := .creditor,
      part := ← d.range leg.extent,starts := refused,established := proof,
      ends := x.received.filter (fun r => !r.1.before refused),
      ground := .refusedTender proper proof,otherwiseAble := proper,preventsPerformance := x.preventedPerformance}
    let changed := {d with case := {c with barriers := (barrier :: c.barriers).eraseDups}}
    result := {result with duties := result.duties.map (fun old => if old.target == leg.target then changed else old)}
  return result

/-- Для любой действительной истории одно соглашение сохраняет все записи
о прекращении и исполнении. Момент последней проверенной операции ограничен
датой запроса. Измениться может право требовать исходное исполнение. -/
theorem signatureSnapshot [DecidableEq Key] [DecidableEq Party] (a : Agreement Key Party)
    (b after : Book Key Party) (cut asOf : Moment) (read : a.bookAt b none cut asOf = .ok after) :
    after = b.throughDate cut := by
  by_cases future : asOf.before cut = true
  · simp [Agreement.bookAt,future,bind,Except.bind,throw,MonadExceptOf.throw] at read
  · by_cases before : cut.before a.signed = true
    · simp [Agreement.bookAt,future,before,pure,Except.pure,bind,Except.bind] at read
      exact read.symm
    · cases valid : a.validate b asOf with
      | error err => simp [Agreement.bookAt,future,before,valid,pure,Except.pure,bind,Except.bind] at read
      | ok v =>
        simp [Agreement.bookAt,future,before,valid,bind,Except.bind,pure,Except.pure] at read
        exact read.symm

theorem signatureAlone [DecidableEq Key] [DecidableEq Party] (a : Agreement Key Party)
    (b after : Book Key Party) (cut asOf : Moment) (read : a.bookAt b none cut asOf = .ok after) :
    after.pacts = b.pacts ∧ after.records = b.records ∧ after.proofs = b.proofs := by
  rw [signatureSnapshot a b after cut asOf read]
  exact ⟨rfl,rfl,rfl⟩

def Agreement.history [DecidableEq Key] [DecidableEq Party] (a : Agreement Key Party) (b : Book Key Party)
    (x : Option (Transfer Key Party)) (target : Target Key Party) (cut asOf : Moment) :
    Except (Issue Key) (Delay.Case Key Party) := do
  let current ← a.bookAt b x cut asOf
  current.history target cut asOf

/-- Остаток и уже просроченная сумма, которую можно потребовать с учётом
отсрочки по п. 4. Вопрос о просрочке каждой из сторон решается по history. -/
structure OriginalPosition where
  remaining : Nat
  demandablePastDue : Delay.Bounds
  deriving DecidableEq

def Agreement.original [DecidableEq Key] [DecidableEq Party] (a : Agreement Key Party) (b : Book Key Party)
    (x : Option (Transfer Key Party)) (target : Target Key Party) (cut asOf : Moment) :
    Except (Issue Key) OriginalPosition := do
  let c ← a.history b x target cut asOf
  let total ← c.position c.whole cut asOf
  let hold := Delay.together [some (!a.allowsOriginalDemandDuringPeriod),a.pact.binding asOf,a.period.within a.signed cut asOf]
  if hold == some false || total.pastDue == 0 then return ⟨total.outstanding,⟨total.pastDue,total.pastDue⟩⟩
  let d ← b.findDuty target
  let parts ← (a.legs.filter (·.target == target)).mapM (fun leg => d.range leg.extent)
  let mut stayed := 0
  for p in c.whole.pieces parts (fun i => parts.any (·.has i)) do
    stayed := stayed+(← c.position p cut asOf).pastDue
  let free := total.pastDue-stayed
  return ⟨total.outstanding,⟨free,if hold == some true then free else total.pastDue⟩⟩

end Obligations.Accord
