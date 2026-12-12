import Obligations.Accord
import Obligations.Penalty
import Obligations.Surety

/-! Сарбаш, гл. 6, § 8, с. 323–325. Проверяем замену одного или нескольких
существующих обязательств. Все суммы исходной книги относятся к единицам
своего предмета. Размер нового исполнения задают стороны. -/
namespace Obligations.Novation
open Surety (Moment)
open ClaimTransfer.Statutory (Evidence)
open Discharge (Target Book Duty Extent)
variable {Party : Type}

inductive Subject where
  | money (unit : String) | ownership (item : String) | use (item : String)
  | work (result : String) | service (act : String)
  deriving DecidableEq

inductive Basis where
  | sale | lease | loan | works | services | restitution | propertyDamage | other (legalGround : String)
  deriving DecidableEq

structure Terms where
  subject : Subject
  /-- Индивидуализированное юридическое основание исполнения. -/
  basis : Basis
  deriving DecidableEq

structure Old (Party : Type) where
  target : Target String Party
  terms : Terms
  extent : Extent := .whole
  deriving DecidableEq

structure Replacement (Party : Type) where
  target : Target String Party
  terms : Terms
  units : Nat
  divisible : Bool
  firstLate : Moment
  deriving DecidableEq

inductive Intent where | replace | parallel | amend | doubtWithAccord deriving DecidableEq
inductive Method where | deposit (held : Nat) | penalty | surety | pledge deriving DecidableEq

structure Security (Party : Type) where
  id : String
  method : Method
  forDebt : Target String Party
  provider : Party
  /-- Явно согласовано продолжение этого обеспечения для новой обязанности. -/
  retainedByParties : Bool
  forExtent : Extent := .whole
  deriving DecidableEq

structure Consent (Party : Type) where
  instrument : String
  oldDebt : Target String Party
  newDebt : Target String Party
  provider : Party
  effective : Moment
  expresslyAgreed : Evidence
  deriving DecidableEq

structure Accrued (Party : Type) where
  forDebt : Target String Party
  target : Target String Party
  keep : Bool := false
  forExtent : Extent := .whole
  deriving DecidableEq

structure Deed (Party : Type) where
  id : String
  signed : Moment
  debtor : Party
  creditor : Party
  originals : List (Old Party)
  replacement : Replacement Party
  intent : Intent
  debtorAssented : Evidence
  creditorAssented : Evidence
  /-- Соблюдена наиболее строгая из применимых форм сделок. -/
  form : Evidence
  essentialTerms : Evidence
  permittedByLawAndNature : Evidence
  accrued : List (Accrued Party) := []
  securities : List (Security Party) := []
  consents : List (Consent Party) := []
  deriving DecidableEq

inductive Status where
  | beforeAgreement | ineffective | noOldDebt | independent | amendment | accord | replaced
  deriving DecidableEq

structure Result (Party : Type) where
  deed : Deed Party
  cut : Moment
  asOf : Moment
  status : Status
  book : Book String Party
  /-- Остатки, прекращённые по каждому исходному обязательству при подписании. -/
  ended : List (Target String Party × Nat) := []
  carried : List (Security Party) := []

private def Replacement.duty (n : Replacement Party) (opens through : Moment) : Duty String Party :=
  let k := n.target
  let ref := Damages.Ref.mk k.contract k.duty "просрочка" k.debtor k.creditor n.firstLate
  ⟨{schedule := ⟨ref,opens,n.units,[⟨n.firstLate,n.units⟩],[],through⟩},n.divisible⟩

def Deed.continues [DecidableEq Party] (a : Deed Party) (s : Security Party) (asOf : Moment) :
    Except (Damages.Issue String) Bool := do
  if !s.retainedByParties then return false
  if s.provider == a.debtor then return true
  let answers := (a.consents.filter (fun v => v.instrument == s.id && v.oldDebt == s.forDebt &&
    v.newDebt == a.replacement.target && v.provider == s.provider && !a.signed.before v.effective)).map
    (fun v => v.expresslyAgreed.atTime asOf)
  let some yes := Discharge.anyOf answers | throw (.factNeeded s.id)
  return yes

theorem thirdPartyWithoutConsent [DecidableEq Party] (a : Deed Party) (s : Security Party)
    (asOf : Moment) (third : s.provider ≠ a.debtor) (absent : a.consents = []) :
    a.continues s asOf = .ok false := by
  cases keep : s.retainedByParties <;>
    simp [Deed.continues,keep,third,absent,Discharge.anyOf] <;> rfl

def Deed.CarriedExactly [DecidableEq Party] (a : Deed Party) (asOf : Moment)
    (source carried : List (Security Party)) : Prop :=
  ∀ s, s ∈ carried ↔ s ∈ source ∧ a.continues s asOf = .ok true

private def Deed.carry [DecidableEq Party] (a : Deed Party) (asOf : Moment)
    (origins : List (Old Party)) : (xs : List (Security Party)) →
    Except (Damages.Issue String) {ys // a.CarriedExactly asOf xs ys}
  | [] => .ok ⟨[],by intro s; simp⟩
  | s :: xs => do
    if !origins.any (fun o => o.target == s.forDebt && o.extent == s.forExtent) ||
        s.provider == a.creditor then throw .scope
    match h : a.continues s asOf with
    | .error e => throw e
    | .ok keep =>
      let ys ← a.carry asOf origins xs
      return ⟨if keep then s :: ys.val else ys.val,by
        intro z
        by_cases eq : z = s
        · subst z
          cases keep <;> simp [ys.property s,h]
        · cases keep <;> simp [List.mem_cons,eq,ys.property z]⟩

def Deed.Certified [DecidableEq Party] (a : Deed Party) (cut asOf : Moment) (r : Result Party) :=
  r.deed = a ∧ r.cut = cut ∧ r.asOf = asOf ∧
  (r.status = .replaced → a.CarriedExactly asOf a.securities.eraseDups r.carried)

private def Deed.finish [DecidableEq Party] (a : Deed Party) (base : Book String Party) (cut asOf : Moment)
    (origins : List (Old Party)) (keys : List (Target String Party)) (fresh : Replacement Party)
    (originalLegs : List (Discharge.Leg String Party)) (ended : List (Target String Party × Nat)) :
    Except (Damages.Issue String) {r // a.Certified cut asOf r} := do
  let mut legs := originalLegs
  let accrued := a.accrued.eraseDups
  let claims := accrued.map Accrued.target
  if claims.eraseDups.length != claims.length then throw .scope
  for x in accrued do
    if !origins.any (fun o => o.target == x.forDebt && o.extent == x.forExtent) ||
        keys.contains x.target || x.target == fresh.target ||
        x.target.debtor != a.debtor || x.target.creditor != a.creditor then throw .scope
    let d ← base.findDuty x.target
    if a.signed.before d.case.schedule.opens then throw .scope
    if !x.keep then legs := ⟨x.target,.whole,none⟩ :: legs
  let securities := a.securities.eraseDups
  if (securities.map Security.id).eraseDups.length != securities.length then throw .scope
  let carried ← a.carry asOf origins securities
  let pact : Discharge.Pact String Party := {
    id := a.id,left := a.debtor,right := a.creditor,effective := a.signed,legs := legs,
    leftAssented := a.debtorAssented,rightAssented := a.creditorAssented,
    lawful := a.permittedByLawAndNature,consistentWithNature := a.essentialTerms}
  pact.validate base
  let book := base.throughDate cut
  return ⟨{deed := a,cut,asOf,status := .replaced,ended := ended.reverse,carried := carried.val,
           book := {book with duties := fresh.duty a.signed cut :: book.duties,pacts := pact :: book.pacts}},
          rfl,rfl,rfl,fun _ => carried.property⟩

/-- Ключ и объём каждой исходной обязанности должны соответствовать праву
указанного кредитора на дату соглашения. В исходную книгу можно передать уже проведённые по
новой обязанности платежи и документы, привязанные к её собственному ключу.
Для иной даты доказательств снова используют исходную историю. -/
private def Deed.checked [DecidableEq Party] (a : Deed Party) (base : Book String Party) (cut asOf : Moment) :
    Except (Damages.Issue String) {r // a.Certified cut asOf r} := do
  if asOf.before cut then throw .chronology
  let done := fun (status : Status) (h : status ≠ .replaced) =>
    (⟨Result.mk a cut asOf status (base.throughDate cut) [] [],rfl,rfl,rfl,
      fun e => False.elim (h e)⟩ : {r // a.Certified cut asOf r})
  if cut.before a.signed then return done .beforeAgreement (by decide)
  let votes := Delay.together [a.debtorAssented.atTime asOf,a.creditorAssented.atTime asOf]
  if votes == some false then return done .ineffective (by decide)
  if votes.isNone then throw (.factNeeded a.id)
  match a.intent with
  | .parallel => return done .independent (by decide)
  | .amend => return done .amendment (by decide)
  | .doubtWithAccord => return done .accord (by decide)
  | .replace => pure ()
  let origins := a.originals.eraseDups
  let keys := origins.map Old.target
  let fresh := a.replacement
  if keys.isEmpty || keys.eraseDups.length != keys.length || a.debtor == a.creditor ||
      fresh.target.debtor != a.debtor || fresh.target.creditor != a.creditor ||
      keys.any (fun k => k.debtor != a.debtor || k.creditor != a.creditor) then throw .scope
  if origins.all (·.terms == fresh.terms) then return done .amendment (by decide)
  let binding := Delay.together [a.form.atTime asOf,a.essentialTerms.atTime asOf,a.permittedByLawAndNature.atTime asOf]
  if binding == some false then return done .ineffective (by decide)
  if binding.isNone then throw (.factNeeded a.id)
  if fresh.units == 0 || keys.contains fresh.target || fresh.firstLate.before a.signed then throw .scope
  let legs := origins.map (fun x => Discharge.Leg.mk x.target x.extent none)
  let mut ended := []
  for x in origins do
    let d ← base.findDuty x.target
    let history ← base.history x.target a.signed asOf
    let part ← d.range x.extent
    let atSign ← history.position part a.signed asOf
    let prior ← history.position part a.signed asOf .beforeEvent
    if prior.outstanding != atSign.outstanding && a.signed != d.case.schedule.opens then throw .chronology
    ended := (x.target,atSign.outstanding) :: ended
  if ended.all (·.2 == 0) then return done .noOldDebt (by decide)
  -- При отпадении только части составного основания нужна квалификация
  -- действия соглашения в остающейся части.
  if ended.any (·.2 == 0) then throw (.factNeeded a.id)
  if base.duties.any (·.target == fresh.target) || base.pacts.any (·.id == a.id) then throw (.conflictingEntry a.id)
  a.finish base cut asOf origins keys fresh legs ended

def Deed.apply [DecidableEq Party] (a : Deed Party) (base : Book String Party) (cut asOf : Moment) :
    Except (Damages.Issue String) (Result Party) :=
  (a.checked base cut asOf).map Subtype.val

theorem Deed.apply_certified [DecidableEq Party] (a : Deed Party) (base : Book String Party)
    (cut asOf : Moment) (r : Result Party) (run : a.apply base cut asOf = .ok r) :
    a.Certified cut asOf r := by
  cases h : a.checked base cut asOf with
  | error e => simp [Deed.apply,h,Except.map] at run
  | ok x =>
    simp [Deed.apply,h,Except.map] at run
    subst r
    exact x.property

private def Deed.targets (a : Deed Party) :=
  a.replacement.target :: a.originals.map Old.target ++ a.accrued.map Accrued.target

/-- Последовательные новации в одной книге. Порядок соглашений с общей
обязанностью уточняется внутри дня. Дубли одного документа пропускаются. -/
def history [DecidableEq Party] (base : Book String Party) (deeds : List (Deed Party)) (cut asOf : Moment) :
    Except (Damages.Issue String) (Book String Party) := do
  if asOf.before cut then throw .chronology
  let deeds := (deeds.filter (fun d => !cut.before d.signed)).eraseDups
  let ordered := deeds.foldr (fun d (rest : List (Deed Party)) =>
    let (earlier,later) := rest.span (fun e => e.signed.before d.signed)
    earlier ++ d :: later) []
  let mut book := base.throughDate cut
  for d in ordered do
    if deeds.any (fun e => e.id == d.id && e != d) then throw (.conflictingEntry d.id)
    if deeds.any (fun e => e.id != d.id && e.signed == d.signed && e.targets.any d.targets.contains) then
      throw .chronology
    book := (← d.apply book cut asOf).book
  return book

def Result.replacementClaim [DecidableEq Party] (r : Result Party) :
    Except (Damages.Issue String) (Option (Obligation Party (Subject × Nat))) := do
  if r.status != .replaced then return none
  let n := r.deed.replacement
  let k := n.target
  let amount ← r.book.remaining k r.cut r.asOf
  return Money.paymentDuty k.debtor k.creditor (Prod.mk n.terms.subject) amount

/-- Перенос старой оговорки о неустойке. Её письменная форма, тариф и
применимость к конкретному нарушению далее проверяются в главе 3. -/
def Result.penaltyClause [DecidableEq Party] (r : Result Party) (id : String) (clause : Penalty.Clause String) :
    Option (Penalty.Clause String) := do
  let s ← r.carried.find? (fun s => s.id == id && s.method == .penalty && s.provider == r.deed.debtor)
  if s.forDebt.duty != clause.debtId then none else some {clause with debtId := r.deed.replacement.target.duty}

/-- Само поручительство и прежние выплаты по его общему лимиту имеют
прежний идентификатор. Обновляется только ссылка на обеспеченный долг. -/
def Result.suretyTerms [DecidableEq Party] (r : Result Party) (prior : Surety.Terms String Party) :
    Option (Surety.Terms String Party) := do
  let s ← r.carried.find? (fun s => s.id == prior.id && s.method == .surety && s.provider == prior.surety)
  if !prior.selects s.forDebt.duty r.deed.debtor r.deed.creditor || !(prior.scope matches .specified _) then none
  else some {prior with scope := .specified r.deed.replacement.target.duty}

/-- Из той же книги выводим исходные данные примера главы 3. Неисполненный
ремонт, принятое исполнение и возникшие убытки дают разные остатки депозита. -/
def Result.repairAccounts [DecidableEq Party] (r : Result Party) (id : String) (establishedLoss := 0)
    (coverageEnded := false) :
    Except (Damages.Issue String) (Obligations.Security.RepairAccounts Party String) := do
  let a := r.deed
  let [old] := a.originals.eraseDups | throw .scope
  let .work repair := a.replacement.terms.subject | throw .scope
  if r.status != .replaced || !(old.terms.subject matches .money _) || a.replacement.units != 1 then throw .scope
  let some s := a.securities.find? (fun s => s.id == id && s.forDebt == old.target && s.provider == a.debtor) | throw .scope
  let .deposit held := s.method | throw .scope
  let some amount := r.ended.lookup old.target | throw .scope
  let n : Obligations.Security.RepairNovation Party String :=
    ⟨a.debtor,a.creditor,repair,amount,held,a.signed.day,r.carried.contains s⟩
  let outstanding ← r.book.remaining a.replacement.target r.cut r.asOf
  if outstanding == 0 && !coverageEnded then
    let h ← r.book.history a.replacement.target r.cut r.asOf
    let actual := {h with ends := h.ends.filter (fun x => x.reason == Delay.EndReason.performance)}
    if (← actual.position actual.whole r.cut r.asOf).outstanding != 0 then throw (.factNeeded id)
  if coverageEnded && outstanding > 0 then throw .scope
  let state := if outstanding == 0 then
    (if establishedLoss == 0 then Obligations.Security.RepairStatus.accepted else .endedWithLoss establishedLoss)
    else (if establishedLoss == 0 then .pending else .ongoingWithLoss establishedLoss)
  return n.accounts r.cut.day state

/-- При сомнении между новацией и отступным применяются условия ст. 409.
Прекращение проводит модель отступного, когда предоставлен согласованный предмет. -/
def Result.accordBook [DecidableEq Party] (r : Result Party) (period : Accord.Period)
    (validAsAccord : Evidence) (delivery : Option (Accord.Transfer String Party)) :
    Except (Damages.Issue String) (Book String Party) := do
  let a := r.deed
  let [old] := a.originals.eraseDups | throw .scope
  let fresh := a.replacement.target
  if r.status != .accord || old.target.debtor != a.debtor || old.target.creditor != a.creditor ||
      fresh.debtor != a.debtor || fresh.creditor != a.creditor then throw .scope
  let accrued := a.accrued.eraseDups
  if accrued.any (fun x => x.forDebt != old.target || x.forExtent != old.extent) then throw .scope
  if same : old.target.duty = fresh.duty then throw .scope else
    let agreement : Accord.Agreement String Party := {
      id := a.id,debt := old.target,substitute := fresh.duty,different := same,signed := a.signed,period,
      debtorAssented := a.debtorAssented,creditorAssented := a.creditorAssented,
      lawful := validAsAccord,consistentWithNature := a.permittedByLawAndNature,
      accessories := accrued.map Accrued.target,
      coverage := .named (⟨old.target,old.extent,none⟩ ::
        (accrued.filter (fun x => !x.keep)).map (fun x => ⟨x.target,.whole,none⟩))}
    agreement.bookAt r.book delivery r.cut r.asOf

inductive CalculationIssue where
  | history (why : Damages.Issue String) | exchange (why : ReciprocalPerformance.Issue)
  | scope | rate | rounding
  deriving DecidableEq

/-- Займ возник из новации. Для соглашения с начислением со следующего
дня на остаток к началу дня. Точная сумма округляется один раз за период. -/
def Result.loanInterest [DecidableEq Party] (r : Result Party) (rateBps : Nat → Option Nat)
    (year : Nat → InterestForUse.Year) (rounding := CurrencyClause.Rounding.exact) :
    Except CalculationIssue Nat := do
  let n := r.deed.replacement
  if r.status != .replaced || n.terms.basis != .loan || !(n.terms.subject matches .money _) then throw .scope
  let h ← (r.book.history n.target r.cut r.asOf).mapError CalculationIssue.history
  let mut total := CurrencyClause.Nominal.whole 0
  for offset in [:r.cut.day-r.deed.signed.day] do
    let day := r.deed.signed.day+offset+1
    let p ← (h.position h.whole ⟨day,0⟩ r.asOf .beforeEvent).mapError CalculationIssue.history
    if p.outstanding == 0 then continue
    let some rate := rateBps day | throw .rate
    total := InterestForUse.add total (InterestForUse.dailyAmount p.outstanding rate (year day))
  (total.quote .one rounding).mapError (fun _ => .rounding)

/-- Замена остатка цены равной суммой займа в той же валюте. Применение
ст. 328 проверяется по встречному предоставлению из первоначальной продажи.
Журнал содержит фактические исполнения этой продажи. -/
def Result.suspendPriceLoan [DecidableEq Party] (r : Result Party) (price : Target String Party)
    (sale : ReciprocalPerformance.Exchange Party Act) (terms : ReciprocalPerformance.Terms)
    (payments : ReciprocalPerformance.Journal) (risk : Option ReciprocalPerformance.Forecast := none) :
    Except CalculationIssue Nat := do
  let [old] := r.deed.originals.eraseDups | throw .scope
  let n := r.deed.replacement
  if r.status != .replaced || old.target != price || old.terms.basis != .sale || n.terms.basis != .loan ||
      old.extent != .whole || !(n.terms.subject matches .money _) || old.terms.subject != n.terms.subject ||
      r.ended.lookup price != some n.units || sale.customer != price.debtor || sale.provider != price.creditor ||
      ReciprocalPerformance.remaining sale payments .customer r.deed.signed.day != n.units then throw .scope
  let balance ← (r.book.remaining n.target r.cut r.asOf).mapError CalculationIssue.history
  let relief ← (ReciprocalPerformance.protection sale terms payments .customer .suspend risk r.cut.day (some balance)).mapError CalculationIssue.exchange
  return relief.qty

end Obligations.Novation
