import Obligations.Discharge

/-! Сарбаш, гл. 6, § 10, с. 327–329. Судьба конкретного предоставления,
встречная обязанность и ответственность за утрату оцениваются раздельно. -/
namespace Obligations.Impossibility
open Discharge
open Surety (Moment)
open ClaimTransfer.Statutory (Evidence)
open Subsidiary (Portion)
open Damages (Issue)
variable {Party Act : Type}
abbrev Key (Party : Type) := Target String Party

structure Means where
  /-- Включает допустимый, хотя бы более дорогой обходной способ. -/
  personally : Evidence
  /-- При помощи третьих лиц с соблюдением закона и условий договора. -/
  throughOthers : Evidence
  permanent : Evidence

def Means.possible (x : Means) (asOf : Moment) :=
  Discharge.anyOf [x.personally.atTime asOf,x.throughOthers.atTime asOf]

theorem availableAlternative (x : Means) (asOf : Moment)
    (available : x.throughOthers.atTime asOf = some true) : x.possible asOf = some true := by
  simp [Means.possible,Discharge.anyOf,available]

/-- Суждение Сарбаша об объективно невозможном с самого начала
предмете. Проверяется перед включением предложенной обязанности в книгу. -/
def atFormation (means : Means) (d : Duty String Party) (asOf : Moment) :
    Except (Issue String) (Option (Duty String Party)) := do
  if asOf.before d.case.schedule.opens then throw .chronology
  let impossible := Delay.together [(means.possible asOf).map (!·),means.permanent.atTime asOf]
  match impossible with
  | some true => return none
  | some false => return some d
  | none => throw (.factNeeded d.target.duty)

inductive DebtorRisk (Party : Type) where
  | assessed (allocation : Evidence)
  /-- Случайная гибель после начала просрочки: риск по ст. 405 берётся
  из истории исполнения и режима ответственности именно этого должника. -/
  | duringDelay (start : Moment) (fault : Responsibility.Case String Party)
      (accidental : Evidence) (otherRisk : Evidence)

structure Loss (Party : Type) where
  id : String
  target : Key Party
  extent : Extent := .whole
  when : Moment
  occurred : Evidence
  means : Means
  debtorRisk : DebtorRisk Party
  /-- Основание ответственности кредитора за убытки помимо установленной
  причинной вины, например квалифицированная просрочка кредитора. -/
  otherCreditorRisk : Evidence
  creditorCausedByFault : Evidence
  /-- Для временного препятствия дата фактического возобновления исполнения. -/
  removed : Option (Moment × Evidence) := none

inductive Status where
  | unaffected | stillPossible | temporarilyBlocked | extinguished | riskRemains
  deriving DecidableEq

structure Result (Party : Type) where
  loss : Loss Party
  cut : Moment
  asOf : Moment
  book : Book String Party
  status : Status
  affected : List Portion := []
  debtorAnswers : Bool := false
  creditorAnswers : Bool := false

private def known (id : String) (fact : Option Bool) : Except (Issue String) Bool :=
  fact.elim (.error (.factNeeded id)) pure

private def Loss.recordExtinction [DecidableEq Party] (e : Loss Party) (book : Book String Party)
    (asOf : Moment) : Except (Issue String) (Book String Party) := do
  let row : Record String Party := ⟨e.target,e.id,e.when,e.extent,e.occurred,.event (.code "416.1") (finding (some true) asOf)⟩
  if book.records.any (fun r => r.target == row.target && r.id == row.id && r != row) then throw (.conflictingEntry e.id)
  return {book with records := (row :: book.records).eraseDups}

/-- Перечень частей, остававшихся предметом обязательства при утрате.
Уже переданные вещи и ранее прощённые доли в него не входят. -/
private def Loss.assess [DecidableEq Party] (e : Loss Party) (base : Book String Party) (cut asOf : Moment) :
    Except (Issue String) {r : Result Party // r.loss = e ∧ r.cut = cut ∧ r.asOf = asOf} := do
  if asOf.before cut then throw .chronology
  let b := base.throughDate cut
  let initial : Result Party := ⟨e,cut,asOf,b,.unaffected,[],false,false⟩
  if cut.before e.when then return ⟨initial,rfl,rfl,rfl⟩
  if !(← known e.id (e.occurred.atTime asOf)) then return ⟨initial,rfl,rfl,rfl⟩
  let d ← base.findDuty e.target
  let p ← d.range e.extent
  if !d.case.schedule.opens.before e.when then throw .chronology
  let h ← base.history e.target e.when asOf
  let parts ← h.openParts p e.when asOf (includeRestorable := true)
  if parts != (← h.openParts p e.when asOf .beforeEvent (includeRestorable := true)) then throw .chronology
  if parts.isEmpty then
    -- Позже внесённый запрет может изменить адрес ранее проведённой
    -- без назначения поставки. Сохраняем доказанную безусловную гибель
    -- вещи, даже когда сейчас весь её диапазон уже зачтён как поставленный.
    if h.schedule.paid.any (fun x => x.amount > 0 && x.when.before e.when) then
      if let .assessed risk := e.debtorRisk then
        if e.means.possible asOf == some false && e.means.permanent.atTime asOf == some true &&
            Discharge.anyOf ([risk,e.otherCreditorRisk,e.creditorCausedByFault].map (·.atTime asOf)) == some false then
          return ⟨{initial with book := ← e.recordExtinction b asOf},rfl,rfl,rfl⟩
    return ⟨initial,rfl,rfl,rfl⟩
  if ← known e.id (e.means.possible asOf) then return ⟨{initial with status := .stillPossible},rfl,rfl,rfl⟩
  if !(← known e.id (e.means.permanent.atTime asOf)) then
    if let some (time,proof) := e.removed then
      if time.before e.when then throw .chronology
      if !cut.before time then
        if ← known e.id (proof.atTime asOf) then return ⟨{initial with status := .stillPossible},rfl,rfl,rfl⟩
    return ⟨{initial with status := .temporarilyBlocked,affected := parts},rfl,rfl,rfl⟩
  let debtor ← match e.debtorRisk with
    | .assessed risk => known e.id (risk.atTime asOf)
    | .duringDelay start fault accident other => do
      let mut risks := []
      for part in parts do
        if other.atTime asOf != some true then
          let terms := (h.schedule.due ++ h.schedule.paid).map Delay.Entry.when
          let barriers := h.barriers.filter (·.ref == h.schedule.ref)
          let changes := terms ++ h.ends.map (·.when) ++ barriers.map (·.starts) ++
            barriers.bind (fun b => b.endings.map Prod.fst) ++
            h.interruptions.bind (fun w => w.starts :: w.resumes.toList)
          for tm in (start :: changes).eraseDups do
            if tm.before start || !tm.before e.when then continue
            let bounds := (← h.position part tm asOf).debtorDelay
            if bounds.possible > 0 && bounds.certain != part.hi-part.lo then throw (.factNeeded e.id)
        let delay ← h.covers fault part (.accidentalImpossibility start e.when accident e.occurred) asOf
        risks := (← known e.id (Discharge.anyOf [other.atTime asOf,delay])) :: risks
      if risks.contains true && risks.contains false then throw (.factNeeded e.id)
      pure (risks.contains true)
  let creditor ← known e.id (Discharge.anyOf [e.otherCreditorRisk.atTime asOf,e.creditorCausedByFault.atTime asOf])
  if debtor || creditor then return ⟨{initial with
    status := .riskRemains,affected := parts,debtorAnswers := debtor,creditorAnswers := creditor},rfl,rfl,rfl⟩
  return ⟨{initial with book := ← e.recordExtinction b asOf, status := .extinguished, affected := parts},rfl,rfl,rfl⟩

def Loss.apply [DecidableEq Party] (e : Loss Party) (base : Book String Party) (cut asOf : Moment) :
    Except (Issue String) (Result Party) :=
  (e.assess base cut asOf).map Subtype.val

/-- Все успешные исходы относятся к исходному событию и тем же двум датам. -/
theorem Loss.apply_context [DecidableEq Party] (e : Loss Party) (b : Book String Party)
    (cut seen : Moment) (r : Result Party) (h : e.apply b cut seen = .ok r) :
    r.loss = e ∧ r.cut = cut ∧ r.asOf = seen := by
  unfold Loss.apply at h
  cases hres : e.assess b cut seen with
  | error err => rw [hres] at h; cases h
  | ok result => rw [hres] at h; cases h; exact result.property

theorem Loss.known_at_cut [DecidableEq Party] (e : Loss Party) (b : Book String Party)
    (cut seen : Moment) (h : e.apply b cut seen = .ok r) : seen.before cut = false := by
  cases clock : seen.before cut with
  | false => rfl
  | true => simp [Loss.apply,Loss.assess,clock,bind,Except.bind,Except.map,throw,MonadExceptOf.throw] at h

theorem Loss.before_event [DecidableEq Party] (e : Loss Party) (b : Book String Party)
    (cut seen : Moment) (clock : seen.before cut = false) (early : cut.before e.when = true) :
    e.apply b cut seen = .ok ⟨e,cut,seen,b.throughDate cut,.unaffected,[],false,false⟩ := by
  simp [Loss.apply,Loss.assess,clock,early,bind,Except.bind,Except.map,pure,Except.pure]

theorem open_part_possible [DecidableEq Party] (e : Loss Party) (b : Book String Party)
    (cut seen : Moment) (d : Duty String Party) (history : Delay.Case String Party)
    (p : Portion) (parts : List Portion) (clock : seen.before cut = false)
    (started : cut.before e.when = false) (occurred : e.occurred.atTime seen = some true)
    (duty : b.findDuty e.target = .ok d) (extent : d.range e.extent = .ok p)
    (afterOpen : d.case.schedule.opens.before e.when = true)
    (read : b.history e.target e.when seen = .ok history)
    (now : history.openParts p e.when seen (includeRestorable := true) = .ok parts)
    (prior : history.openParts p e.when seen .beforeEvent (includeRestorable := true) = .ok parts)
    (live : parts.isEmpty = false) (possible : e.means.possible seen = some true) :
    e.apply b cut seen = .ok ⟨e,cut,seen,b.throughDate cut,.stillPossible,[],false,false⟩ := by
  simp [Loss.apply,Loss.assess,Except.map,known,clock,started,occurred,duty,extent,afterOpen,read,now,prior,live,
    possible,bind,Except.bind,pure,Except.pure,Option.elim]

/-- Постоянная утрата попадает в историю исполнения для главы 5, в том
числе когда сторона по-прежнему отвечает деньгами за невозможность. -/
def Result.performanceHistory [DecidableEq Party] (r : Result Party) :
    Except (Issue String) (Delay.Case String Party) := do
  let k := r.loss.target
  let h ← r.book.history k r.cut r.asOf
  if r.status != .riskRemains && r.status != .extinguished then return h
  let ends := r.affected.map (fun p => Delay.EndOfPerformance.mk h.schedule.ref
    (r.loss.id ++ "/натура/" ++ toString p.lo) r.loss.when p .impossibleInKind (finding (some true) r.asOf))
  return {h with ends := (ends ++ h.ends).eraseDups}

/-- Сколько единиц предмета остаётся доступно для исполнения в натуре.
Срок требования и иные судебные возражения проверяются отдельно. -/
def Result.inKind [DecidableEq Party] (r : Result Party) : Except (Issue String) Nat := do
  let k := r.loss.target
  if r.status != .temporarilyBlocked then
    let h ← r.performanceHistory
    return (← h.position h.whole r.cut r.asOf).outstanding
  let left ← r.book.remaining k r.cut r.asOf
  let mut blocked := 0
  for part in r.affected do
    blocked := blocked + (← r.book.remaining k r.cut r.asOf (.part part))
  return left-blocked

/-- Требование об убытках проходит через общий расчёт главы 5. Утрата статьи
дохода, причинная связь, лимиты, ранее выплаченное и встречная вина учитываются там. -/
def Result.lossAward [DecidableEq Party] (r : Result Party) (againstDebtor : Bool)
    (file : Damages.File String Party) (pay : String → Nat → Act) :
    Except (Issue String) (Damages.Award Party Act) := do
  let k := r.loss.target
  let (debtor,creditor) := if againstDebtor then (k.debtor,k.creditor) else (k.creditor,k.debtor)
  let ref := Damages.Ref.mk k.contract k.duty r.loss.id debtor creditor r.loss.when
  if file.ref != ref then throw .scope
  let liable := if againstDebtor then r.debtorAnswers else r.creditorAnswers
  file.award (some ⟨ref,if liable then .liable else .excused⟩) r.cut r.asOf pay

structure PriceTerms (Party : Type) where
  target : Key Party
  /-- Риск неполучения встречного предоставления при данном договоре
  и на данном этапе (например, по ст. 459 или 705). -/
  buyerBearsPriceRisk : Evidence
  /-- Иное основание прекращает цену в тот же момент, например договорное
  условие о последствиях утраты. Позднее расторжение вносится своей датой. -/
  otherGroundEndsPriceAtLoss : Evidence
  /-- Проверены основания возврата аванса, в т.ч. отсутствие другого
  основания удерживать его. -/
  advanceReturnDue : Evidence

structure PriceResult (Party : Type) where
  book : Book String Party
  creditedBeforeLoss : Nat
  barredByCreditorFault : Nat
  /-- Первоначальный размер возврата аванса по затронутой части. -/
  returnPrincipal : Nat

/-- Двусторонняя продажа с одинаковой ценой за единицу. Нумерация долей
цены привязана к единицам товара условиями рассматриваемого обмена. -/
def Result.price [DecidableEq Party] (r : Result Party) (exchange : ReciprocalPerformance.Exchange Party Act)
    (terms : PriceTerms Party) : Except (Issue String) (PriceResult Party) := do
  let k := r.loss.target
  let key := terms.target
  let items ← r.book.findDuty k
  let money ← r.book.findDuty key
  if key.contract != k.contract || key.creditor != k.debtor || key.debtor != k.creditor ||
      exchange.provider != k.debtor || exchange.customer != k.creditor ||
      items.case.schedule.units != exchange.count || money.case.schedule.units != exchange.count*exchange.unitPrice then throw .scope
  if r.status != .extinguished && r.status != .riskRemains then return ⟨r.book,0,0,0⟩
  let retained ← known r.loss.id (terms.buyerBearsPriceRisk.atTime r.asOf)
  let ends ← if retained then pure false else if r.status == .extinguished then pure true
    else known r.loss.id (terms.otherGroundEndsPriceAtLoss.atTime r.asOf)
  let mut credited := 0
  let mut book := r.book
  for p in r.affected do
    let extent := Extent.part ⟨p.lo*exchange.unitPrice,p.hi*exchange.unitPrice⟩
    let h ← r.book.history key r.loss.when r.asOf
    let q ← money.range extent
    if (← h.openParts q r.loss.when r.asOf) != (← h.openParts q r.loss.when r.asOf .beforeEvent) then throw .chronology
    let rows ← r.book.performanceCredits key extent r.loss.when r.asOf
    credited := credited + rows.foldl (fun n x => n+x.amount) 0
    if ends then
      let id := r.loss.id ++ "/цена/" ++ toString p.lo
      let yes := finding (some true) r.asOf
      let row : Record String Party := ⟨key,id,r.loss.when,extent,yes,.event (.code "встречное предоставление") yes⟩
      if book.records.any (fun x => x.target == key && x.id == id && x != row) then throw (.conflictingEntry id)
      book := {book with records := (row :: book.records).eraseDups}
  let culpable ← if credited == 0 then pure false else known r.loss.id (r.loss.creditorCausedByFault.atTime r.asOf)
  let returnable ← if credited == 0 || !ends || culpable then pure false else known r.loss.id (terms.advanceReturnDue.atTime r.asOf)
  return ⟨book,credited,if culpable then credited else 0,if returnable then credited else 0⟩

/-- Возврат аванса отражается как отдельная денежная обязанность продавца.
Последующие перечисления по её ключу обрабатывает общая книга. -/
def Result.withPriceReturn [DecidableEq Party] (r : Result Party)
    (exchange : ReciprocalPerformance.Exchange Party Act) (terms : PriceTerms Party)
    (refund : Key Party) (firstLate : Moment) : Except (Issue String) (Book String Party) := do
  let price ← r.price exchange terms
  if price.returnPrincipal == 0 then return price.book
  let start := r.loss.when
  if refund.contract != terms.target.contract || refund.debtor != exchange.provider ||
      refund.creditor != exchange.customer || firstLate.before start ||
      price.book.duties.any (·.target == refund) then throw .scope
  let ref := Damages.Ref.mk refund.contract refund.duty "просрочка возврата" refund.debtor refund.creditor firstLate
  let principal := price.returnPrincipal
  let duty : Duty String Party := ⟨{schedule := ⟨ref,start,principal,[⟨firstLate,principal⟩],[],r.cut⟩},true⟩
  return {price.book with duties := duty :: price.book.duties}

end Obligations.Impossibility
