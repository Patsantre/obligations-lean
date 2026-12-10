import Obligations.GuaranteeCommencement

/-! Ст. 378 ГК РФ. Отказ правообладателя, соглашение сторон и возврат
документа. Отметка доставки и полномочия подписанта устанавливаются по делу. -/
namespace Obligations.IndependentGuarantee.Release
open Surety (Moment)
variable {Key Party : Type}

inductive Basis where | paid | expired | waiver | agreement deriving DecidableEq
inductive Accrued where | retained | released | needsConstruction deriving DecidableEq

/-- Полное прекращение возможности новых предъявлений. Условия могут
отдельно сохранить определённые уже предъявленные требования. -/
structure Scope (Key : Type) where
  savedDemands : List Key := []
  priorLiability : Accrued := .needsConstruction
  deriving DecidableEq

structure Statement (Key Party : Type) where
  guarantee : Key
  /-- Идентификатор одного и того же текста, включая объём освобождения. -/
  text : Key
  sender : Party
  toParty : Party
  made : Moment
  authorized : Bool := true
  /-- Установлено именно волеизъявление о прекращении либо согласие
  с определённым текстом. Переговоры и отзыв одного письма этого не дают. -/
  operative : Bool := true
  deriving DecidableEq

structure Agreement (Key Party : Type) where
  offer : Statement Key Party
  offerReceived : Moment
  acceptance : Statement Key Party
  deriving DecidableEq

inductive ReturnedItem where | issuedInstrument | acceptedEquivalent | copyOnly deriving DecidableEq

structure Return (Key Party : Type) where
  guarantee : Key
  recipient : Party
  /-- Чьё надлежащее исполнение условия о возврате представляет доставка. -/
  forHolder : Party
  item : ReturnedItem
  /-- Если право сменило владельца между заявлением и исполнением
  условия о возврате, установлен ли эффект заявления для правопреемника. -/
  bindsSuccessor : Option Bool := none
  deriving DecidableEq

inductive Act (Key Party : Type) where
  | waiver (statement : Statement Key Party) (scope : Scope Key)
  | agreement (signed : Agreement Key Party) (scope : Scope Key) (requiresReturn : Option Bool := none)
  | returnClause (signed : Agreement Key Party) (requiresReturn : Bool) (includesPending : Bool := false)
  | returned (item : Return Key Party)
  deriving DecidableEq

structure End (Key : Type) where
  atTime : Moment
  basis : Basis
  scope : Scope Key
  deriving DecidableEq

structure Pending (Key Party : Type) where
  basis : Basis
  atTime : Moment
  holder : Party
  scope : Scope Key
  deriving DecidableEq

structure Book (Key Party : Type) where
  agreedReturn : Option Bool := none
  documentBack : Bool := false
  pending : List (Pending Key Party) := []
  ends : List (End Key) := []

inductive Issue where | chronology | holderInTransit | concurrent | accruedScope deriving DecidableEq

private def onOrBefore (a b : Moment) : Bool := !b.before a

private def Statement.from [DecidableEq Key] [DecidableEq Party] (l : Statement Key Party)
    (instrument : Key) (sender recipient : Party) : Bool :=
  l.guarantee = instrument && l.sender = sender && l.toParty = recipient && l.authorized && l.operative

private def Agreement.formed [DecidableEq Key] [DecidableEq Party] (a : Agreement Key Party)
    (instrument : Key) (bank : Party) (holderAt : Moment → Party) (atTime : Moment) : Except Issue Bool := do
  let holder := holderAt atTime
  let first := a.offer
  let last := a.acceptance
  if first.guarantee != instrument || last.guarantee != instrument then return false
  if atTime.before last.made || last.made.before a.offerReceived || a.offerReceived.before first.made then
    throw .chronology
  if first.text != last.text then return false
  let direct := first.from instrument bank holder && last.from instrument holder bank
  let reverse := first.from instrument holder bank && last.from instrument bank holder
  if !direct && !reverse then return false
  if holderAt first.made != holder || holderAt last.made != holder then throw .holderInTransit
  return true

private def Book.record (b : Book Key Party) (ground : Basis) (atTime : Moment) (scope : Scope Key)
    (holder : Party) (needsReturn : Bool) : Book Key Party :=
  if needsReturn && !b.documentBack then {b with pending := b.pending ++ [⟨ground,atTime,holder,scope⟩]}
  else {b with ends := b.ends ++ [⟨atTime,ground,scope⟩]}

def Book.apply [DecidableEq Key] [DecidableEq Party] (b : Book Key Party) (instrument : Key)
    (bank : Party) (holderAt : Moment → Party) (initialReturn : Bool) (atTime : Moment)
    (act : Act Key Party) : Except Issue (Book Key Party) := do
  let holder := holderAt atTime
  let needsReturn := b.agreedReturn.getD initialReturn
  match act with
  | .waiver l scope =>
    if l.guarantee != instrument then return b
    if atTime.before l.made then throw .chronology
    if !l.from instrument (holderAt l.made) bank then return b
    if l.sender != holder then throw .holderInTransit
    return b.record .waiver atTime scope holder needsReturn
  | .agreement a scope requirement =>
    if !(← a.formed instrument bank holderAt atTime) then return b
    return b.record .agreement atTime scope holder (requirement.getD needsReturn)
  | .returnClause a required includesPending =>
    if !(← a.formed instrument bank holderAt atTime) then return b
    if required || !includesPending || b.pending.isEmpty then return {b with agreedReturn := some required}
    let mut ends := b.ends
    for p in b.pending do
      if p.holder != holder then throw .holderInTransit
      ends := ends ++ [⟨atTime,p.basis,p.scope⟩]
    return {b with agreedReturn := some false, pending := [], ends := ends}
  | .returned r =>
    if r.guarantee != instrument || r.recipient != bank || r.forHolder != holder || r.item = .copyOnly then return b
    let mut ends := b.ends
    for p in b.pending do
      if p.holder != holder then
        let some bound := r.bindsSuccessor | throw .holderInTransit
        if !bound then continue
      ends := ends ++ [⟨atTime,p.basis,p.scope⟩]
    return {b with documentBack := true, pending := [], ends := ends}

theorem returnAloneKeepsRights [DecidableEq Key] [DecidableEq Party] (b : Book Key Party)
    (instrument : Key) (bank : Party) (holderAt : Moment → Party) (t : Moment) (initial : Bool)
    (noAct : b.pending = []) :
    ((b.apply instrument bank holderAt initial t
      (.returned ⟨instrument,bank,holderAt t,.issuedInstrument,none⟩)).map Book.ends) = .ok b.ends := by
  simp [Book.apply,noAct]
  rfl

def Book.closed (b : Book Key Party) (atTime : Moment) : Bool :=
  b.ends.any (fun e => onOrBefore e.atTime atTime)

def Book.bars [DecidableEq Key] (b : Book Key Party) (id : Key) (filed asOf : Moment) : Except Issue Bool := do
  for e in b.ends do
    if !onOrBefore e.atTime asOf then continue
    if !e.scope.savedDemands.contains id then return true
    if e.atTime = filed then throw .concurrent
    if e.atTime.before filed then return true
  return false

/-- Судьба уже возникшего самостоятельного требования. Само по себе полное
исполнение основной суммы или истечение срока сюда не попадают. -/
def Book.keepsAccrued (b : Book Key Party) (arose asOf : Moment) : Except Issue Bool := do
  let later := b.ends.filter (fun e => onOrBefore arose e.atTime && onOrBefore e.atTime asOf)
  if later.any (fun e => e.scope.priorLiability = .released) then return false
  if later.any (fun e => e.scope.priorLiability = .needsConstruction) then throw .accruedScope
  return true

end Obligations.IndependentGuarantee.Release
