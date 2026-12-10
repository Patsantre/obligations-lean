import Obligations.SuretyDeadline

/-! Гл. 3, § 12, пп. 2–5. Одно согласованное кредитором и должником изменение
конкретного взноса и одна установленная перемена должника. -/
namespace Obligations.Surety
namespace Change
open Deadline
variable {Party : Type}

inductive Maturity where
  | fixed (date : Date)
  /-- Если платёж уже стал срочным, указывают последний день для его внесения. -/
  | openTerm (payableOn : Option Date)

def Maturity.last : Maturity → Option Nat
  | .fixed d => some d.serial
  | .openTerm d => d.map Date.serial

def Maturity.clock : Maturity → MainTerm
  | .fixed d => .dated d
  | .openTerm _ => .undeterminedOrOnDemand

structure Conditions where
  principal : Nat
  annualBps : Nat
  maturity : Maturity

structure Bounds where
  maxPrincipal : Option Nat := none
  maxAnnualBps : Option Nat := none
  earliestDue : Option Nat := none
  latestDue : Option Nat := none

/-- Явное предварительное согласие действует в названных им пределах.
Каждая изменённая дата здесь должна быть определима. Иное установленное
ухудшение требует отдельного согласия. -/
def Bounds.includes (b : Bounds) (old new : Conditions) : Bool :=
  let principalOK := new.principal ≤ old.principal || b.maxPrincipal.any (new.principal ≤ ·)
  let rateOK := new.annualBps ≤ old.annualBps || b.maxAnnualBps.any (new.annualBps ≤ ·)
  let timeOK := match old.maturity, new.maturity with
    | .fixed a, .fixed z =>
      if z.serial = a.serial then true
      else if z.serial < a.serial then b.earliestDue.any (· ≤ z.serial)
      else b.latestDue.any (z.serial ≤ ·)
    | .openTerm a, .openTerm z => a.map Date.serial == z.map Date.serial
    | _, _ => false
  principalOK && rateOK && timeOK

structure CappedIncreases where
  principalCeiling : Option Nat := none
  rateCeiling : Option Nat := none

/-- Прямо согласованная ответственность за денежное увеличение в части
до указанного предела, в том числе когда повышение больше предела. -/
def CappedIncreases.cover (b : CappedIncreases) (old new : Conditions) : Conditions :=
  let within := fun (initial current : Nat) (ceiling : Option Nat) => min current (max initial (ceiling.getD initial))
  {old with
    principal := within old.principal new.principal b.principalCeiling
    annualBps := within old.annualBps new.annualBps b.rateCeiling}

structure Approval where
  receivedOn : Nat
  coversFrom : Nat

structure Amendment where
  effectiveOn : Nat
  revised : Conditions
  advance : Option Bounds := none
  cappedIncreases : Option CappedIncreases := none
  specific : Option Approval := none
  otherDisadvantageEstablished : Bool := false

structure Reading where
  debtor : Conditions
  surety : Conditions

/-- Оценка на дату factDay с учётом уже полученного к asOf согласия.
Положительное решение по конкретному изменению может прямо охватывать
более ранний период. Общее обещание без определённых пределов его не заменяет. -/
def reading (old : Conditions) (change : Option Amendment) (factDay asOf : Nat) : Reading :=
  match change with
  | none => ⟨old,old⟩
  | some a =>
    if factDay < a.effectiveOn then ⟨old,old⟩
    else
      let specific := a.specific.any (fun yes => yes.receivedOn ≤ asOf && yes.coversFrom ≤ factDay)
      let permitted := !a.otherDisadvantageEstablished && (a.advance.getD {}).includes old a.revised
      let fallback := a.cappedIncreases.elim old (fun bounds => bounds.cover old a.revised)
      ⟨a.revised, if specific || permitted then a.revised else fallback⟩

/-- Отдельно установленное основание досрочного возврата уже реализовано,
срок исполнения требования истёк в last. Поле againstSurety указывает,
охватывает ли это основание обязательство в пределах поручительства. -/
structure Acceleration where
  effectiveOn : Nat
  last : Nat
  ordered : effectiveOn ≤ last
  againstSurety : Bool := true

def acceleratedLast (original : Option Nat) (acceleration : Option Acceleration) (day : Nat)
    (forSurety : Bool) : Option Nat := do
  if let some a := acceleration then
    if a.effectiveOn ≤ day && (!forSurety || a.againstSurety) then
      return original.elim a.last (min a.last)
  original

structure DueDates where
  debtor : Option Nat
  surety : Option Nat
  deriving DecidableEq

def Reading.dueDates (r : Reading) (acceleration : Option Acceleration) (day : Nat) : DueDates :=
  let actual := acceleratedLast r.debtor.maturity.last acceleration day false
  let agreedDate := acceleratedLast r.surety.maturity.last acceleration day true
  ⟨actual, do return max (← actual) (← agreedDate)⟩

theorem noEarlierDemand (r : Reading) (acc : Option Acceleration) (day endDay : Nat)
    (h : (r.dueDates acc day).surety = some endDay) :
    ∃ actual, (r.dueDates acc day).debtor = some actual ∧ actual ≤ endDay := by
  unfold Reading.dueDates at *
  cases hd : acceleratedLast r.debtor.maturity.last acc day false <;>
    cases hs : acceleratedLast r.surety.maturity.last acc day true <;>
    simp [hd, hs] at h ⊢ <;> omega

inductive ConsentToTransfer (Party : Type) where
  | absent
  | generalWords
  /-- Явно определённое лицо или круг лиц. -/
  | definedClass (member : Party → Bool)

structure Transfer (Party : Type) where
  successor : Party
  effectiveOn : Nat
  advance : ConsentToTransfer Party := .absent
  /-- День направления уведомления и конец установленного разумного срока. -/
  notice : Option PerformanceTerm.Window := none
  /-- Явное согласие именно на этого должника, полученное кредитором. -/
  expressConsent : Option (Party × Nat) := none

inductive Succession (Party : Type) where
  | none
  | debtTransfer (change : Transfer Party)
  | reorganization (onDay : Nat) (successor : Party)
  /-- Один принявший наследство наследник. При строго личном обязательстве
  отдельно установлено прекращение долга смертью. -/
  | death (onDay : Nat) (heir : Heir Party) (debtSurvives : Bool)

inductive Standing where | continues | awaitingConsent | ended deriving DecidableEq
structure Parties (Party : Type) where
  debtor : Party
  standing : Standing
  estateCap : Option Nat := none

def Succession.atDay [DecidableEq Party] (s : Succession Party) (original : Party) (day : Nat) : Parties Party :=
  match s with
  | .none => ⟨original,.continues,Option.none⟩
  | .reorganization atDay new => ⟨if day < atDay then original else new,.continues,Option.none⟩
  | .death atDay heir survives =>
    if day < atDay then ⟨original,.continues,Option.none⟩
    else ⟨heir.party,if survives then .continues else .ended,
      some (if survives then heir.inheritedValue - heir.usedForEstateDebts else 0)⟩
  | .debtTransfer t =>
    if day < t.effectiveOn then ⟨original,.continues,Option.none⟩
    else
      let already := match t.advance with | .definedClass member => member t.successor | _ => false
      let timely := t.expressConsent.any fun (person, onDay) =>
        person = t.successor && onDay ≤ day && !t.notice.any (fun w => w.last < onDay)
      let standing := if already || timely then Standing.continues
        else if t.notice.any (fun w => w.last < day) then .ended else .awaitingConsent
      ⟨t.successor,standing,Option.none⟩

inductive TenderContent where
  | money (offered required : Nat)
  | inKind (personalToDebtor : Bool)
  | proposedCompensation | proposedNewMethod

structure Refusal (Party : Type) where
  provider : Party
  recipient : Party
  offeredOn : Nat
  refusedOn : Nat
  content : TenderContent
  /-- Надлежащее место, срок, предмет и иные условия предложения.
  required относится ко всему надлежащему предоставлению в данном эпизоде. -/
  otherwiseProper : Bool
  /-- При частичном предложении объём последствий установлен по делу. -/
  affectedTranche : Option Nat := none

def Refusal.ends [DecidableEq Party] (r : Refusal Party) (debtor creditor surety : Party)
    (tranche day : Nat) : Bool :=
  r.offeredOn ≤ r.refusedOn && r.refusedOn ≤ day && r.otherwiseProper &&
    r.recipient = creditor && (r.provider = debtor || r.provider = surety) &&
    !r.affectedTranche.any (· != tranche) && match r.content with
      | .money offered required => required > 0 && offered = required
      | .inKind personal => !personal || r.provider = debtor
      | .proposedCompensation | .proposedNewMethod => false

def Refusal.endsInKind [DecidableEq Party] [DecidableEq Act] (r : Refusal Party)
    (underlying : Obligation Party Act) (offered : Act) (surety : Party) (tranche day : Nat) : Bool :=
  match r.content with
  | .inKind _ => underlying.content = .perform offered &&
      r.ends underlying.debtor underlying.creditor surety tranche day
  | _ => false

end Change
end Obligations.Surety
