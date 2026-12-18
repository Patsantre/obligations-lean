import Audit.Trial272.Moments

/-!
Отбор и прямой расчёт используют общие предпосылки о хронологии.
Первоначальный срок остаётся в объявлении. Перенос возможен только в
отдельной реконструкции о заранее определённой дате исполнения.
-/
namespace Obligations.Audit.JointFive.Timeline
open Surety (Moment)
open AssignedSetoff (Reading)
open Trial272

inductive Meaning where
  | actualMaturity
  | priorDateWithDeferral
  deriving DecidableEq, Repr

structure Dates where
  basis : Moment
  opens : Moment
  due : Option Moment
  service : Moment
  declaration : Moment
  assessment : Moment
  known : Moment
  deriving DecidableEq

inductive Issue where
  | beforeBasis
  | premature
  | pendingDeclaration
  | incompleteView
  | execution (failure : Cession.Failure)
  deriving DecidableEq

inductive Handling where
  | unchanged
  | deferUntilOpen
  deriving DecidableEq, Repr

def premature (d : Dates) := d.due.any (fun m => m.before d.opens)

/-- Только исходные даты и значение поля срока. -/
def screen (d : Dates) (meaning : Meaning) : Except Issue Handling :=
  if d.opens.before d.basis then .error .beforeBasis
  else if d.known.before d.assessment then .error .incompleteView
  else if d.assessment.before d.declaration then .error .pendingDeclaration
  else if premature d then
    match meaning with
    | .actualMaturity => .error .premature
    | .priorDateWithDeferral => .ok .deferUntilOpen
  else .ok .unchanged

def selected (d : Dates) (meaning : Meaning) : Bool :=
  !d.opens.before d.basis && !d.known.before d.assessment && !d.assessment.before d.declaration &&
    (!premature d || meaning == .priorDateWithDeferral)

structure Deal where
  face : Nat := 100
  paid : Nat := 10
  share : Nat := 60
  counter : Nat := 50
  cap : Nat := 40
  sender : Cession.Sender := .old
  receipt : Option Bool := some true
  learned : Option Moment := none
  lawBan : Bool := false
  specialConsent : Bool := false
  covenant : Bool := false
  consent : Bool := false
  lossClaim : Bool := false
  deriving DecidableEq

structure File where
  dates : Dates
  deal : Deal := {}
  reading : Reading := .sarbash2016
  meaning : Meaning := .actualMaturity
  deriving DecidableEq

def File.input (f : File) : Cession.Input :=
  let a := f.deal
  ⟨{face := a.face,paid := a.paid,share := a.share,counter := a.counter,cap := a.cap,
    arisen := f.dates.opens.day,sender := a.sender,receipt := a.receipt,
    learned := a.learned.getD f.dates.service,lawBan := a.lawBan,
    specialConsent := a.specialConsent,covenant := a.covenant,consent := a.consent},
    f.dates.assessment,f.dates.known,f.reading⟩

def File.admission (f : File) : ClaimTransfer.Admission.Case String Nat Setoff.Subject :=
  let a := f.input
  let base := Cession.admission a
  let n := Cession.letter a.history (Cession.visible a)
  let l := {n with
    sent := ⟨f.dates.service.day,0⟩
    delivery := match Cession.visible a with
      | some true => .received f.dates.service
      | some false => .notDelivered
      | none => .unproved}
  {base with ledger := {base.ledger with notices := [l]}}

def File.duty (f : File) : Discharge.Duty String Nat :=
  let duty := Cession.duty f.input
  let sc := duty.case.schedule
  let key := if f.deal.lossClaim then
    {sc.ref with contract := "works",duty := "loss",episode := "breach",occurred := f.dates.opens}
    else sc.ref
  {duty with case := {duty.case with schedule := {sc with ref := key, opens := f.dates.opens}}}

def File.book (f : File) : Discharge.Book String Nat := {duties := [f.duty]}

def File.origin (f : File) : AssignedSetoff.Basis Nat :=
  ⟨if f.deal.lossClaim then "works-breach" else "refund-source",f.duty.target,f.dates.basis,true⟩

def File.issue (f : File) (n : Setoff.Notice Nat) : Setoff.Notice Nat :=
  let term := f.dates.due.elim n.active.term
    (fun x => Setoff.Term.dated [⟨x,f.deal.counter⟩])
  {n with
   active := {n.active with target := f.duty.target, term}
   delivery := .received f.dates.declaration.day
   orderInDay := f.dates.declaration.withinDay}

def raw (f : File) : Except Cession.Failure Cession.Raw :=
  Cession.execute f.input f.admission f.book f.origin f.issue

structure Result where
  original : File
  treatment : Handling
  result : Cession.Raw

def proceed (f : File) (h : Handling) : Except Issue Result :=
  match raw f with
  | .error cause => .error (.execution cause)
  | .ok p => .ok ⟨f,h,p⟩

def direct (f : File) : Except Issue Result :=
  match screen f.dates f.meaning with
  | .error e => .error e
  | .ok h => proceed f h

/-- Выбор из списка не использует рассчитанную сумму или готовый ответ. -/
def throughFilter (f : File) : Option (Except Issue Result) :=
  if selected f.dates f.meaning then
    some (proceed f (if premature f.dates then .deferUntilOpen else .unchanged))
  else none

/-- Остатки в ведомости зачёта читаются на её собственную дату.
Более позднюю дату обслуживает общий журнал с поступившими записями. -/
def Result.readStatement (z : Result) : Except (Damages.Issue String) (List Nat) := do
  let t := Cession.totals z.original.input z.result
  let r := z.result.2
  let l := r.ledger
  let a ← l.remaining r.notice.active.target l.asOf
  let b ← l.remaining r.notice.passive.target l.asOf
  return [bit t.compliant,t.transferred,t.applied,t.old,t.new,a,b,l.entries.length,l.book.records.length]

def Result.values (z : Result) := z.readStatement.toOption.getD []
def Result.effects (z : Result) := z.result.2.ledger.entries.map (fun e => e.effective)
def Result.totals (z : Result) := Cession.totals z.original.input z.result

def day := Cession.day
def days (b o m : Nat) : Dates :=
  ⟨day b,day o,if m == 0 then none else some (day m),day 10,day 20,day 20,day 20⟩

def within (b o m : Nat) : Dates :=
  ⟨⟨10,b⟩,⟨10,o⟩,if m == 3 then none else some ⟨10,m⟩,⟨10,1⟩,day 20,day 20,day 20⟩

end Obligations.Audit.JointFive.Timeline
