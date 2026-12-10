import Obligations.IndependentGuarantee
import Obligations.SuretyExtinction

/-! Сарбаш, гл. 3, § 16, с. 180–182. Полная договорная уступка прав
бенефициара и установленный переход основного требования. Отметка времени
означает юридический момент перехода, который может отличаться от подписания. -/
namespace Obligations.IndependentGuarantee.Cession
open Surety (Moment)
variable {Key Party : Type}

structure Move (Key Party : Type) where
  right : Key
  debtor : Party
  fromParty : Party
  toParty : Party
  effective : Moment
  deriving DecidableEq

structure MainHistory (Key Party : Type) where
  moves : List (Move Key Party) := []
  /-- История переходов обеспеченного требования установлена до этой отметки. -/
  completeThrough : Option Moment := none
  /-- Документированная очерёдность конкретных переходов с одной отметкой. -/
  immediate : List (Move Key Party × Move Key Party) := []

inductive Issue where
  | incompleteMainHistory | inconsistentMainHistory | contestedEffect | merger | accruedRight | pendingProposal | futureRight
  deriving DecidableEq

structure Title (Key Party : Type) where
  holder : Party
  lastMove : Option (Move Key Party) := none

/-- В этом деле принципал — должник, исходный бенефициар — кредитор
по указанному в гарантии основному обязательству. -/
def MainHistory.atTime [DecidableEq Key] [DecidableEq Party] (h : MainHistory Key Party)
    (g : Terms Key Party) (atTime : Moment) : Except Issue (Title Key Party) := do
  if !h.completeThrough.any (fun last => !last.before atTime) then throw .incompleteMainHistory
  let mut title : Title Key Party := {holder := g.beneficiary}
  for m in h.moves do
    if m.right = g.secured && m.debtor = g.principal && !atTime.before m.effective then
      if m.fromParty != title.holder || m.fromParty = m.toParty ||
          title.lastMove.any (fun old => !old.effective.before m.effective &&
            !(old.effective == m.effective && h.immediate.contains (old,m))) then throw .inconsistentMainHistory
      if m.toParty = g.principal then throw .merger
      title := ⟨m.toParty,some m⟩
  return title

structure Consent (Key Party : Type) where
  instrument : Key
  deal : Key
  guarantor : Party
  fromParty : Party
  toParty : Party
  /-- Юридически действующее идентифицированное согласие на эту сделку. -/
  effective : Moment

structure Deal (Key Party : Type) where
  id : Key
  instrument : Key
  fromParty : Party
  toParty : Party
  consent : Option (Consent Key Party) := none
  /-- При условной сделке право переходит только по выполнении условий.
  Последствия безусловно совершённой сделки при недостающем согласии
  или отсутствии разрешающей оговорки требуют отдельной квалификации. -/
  conditionalOnPermission : Bool := false

inductive Finding where
  | differentInstrument | wrongTransferor | sameHolder | isolated | noClause | needsConsent | transferred
  deriving DecidableEq

def Deal.paired [DecidableEq Party] (d : Deal Key Party) (title : Title Key Party) (t : Moment) : Bool :=
  title.lastMove.any (fun m => m.effective = t && m.fromParty = d.fromParty && m.toParty = d.toParty)

def Deal.hasConsent [DecidableEq Key] [DecidableEq Party] (d : Deal Key Party)
    (guarantor : Party) (t : Moment) : Bool :=
  d.consent.any (fun a => a.instrument = d.instrument && a.deal = d.id && a.guarantor = guarantor &&
    a.fromParty = d.fromParty && a.toParty = d.toParty && !t.before a.effective)

/-- Оговорка и согласие относятся к разным пунктам ст. 372. Совпадение
основной уступки проверяется также при отказе гаранта от отдельного согласия. -/
def Deal.underClause [DecidableEq Key] [DecidableEq Party] (d : Deal Key Party)
    (clause : AssignmentClause) (guarantor : Party) (title : Title Key Party) (t : Moment) : Finding :=
  if !d.paired title t then .isolated else
    match clause with
    | .prohibited => .noClause
    | .withConsent => if d.hasConsent guarantor t then .transferred else .needsConsent
    | .withoutConsent => .transferred

theorem transferRequiresPairedMove [DecidableEq Key] [DecidableEq Party] (d : Deal Key Party)
    (c : AssignmentClause) (bank : Party) (title : Title Key Party) (t : Moment)
    (ok : d.underClause c bank title t = .transferred) : d.paired title t = true := by
  cases h : d.paired title t <;> simp_all [Deal.underClause]

theorem transferWithConsentIff [DecidableEq Key] [DecidableEq Party] (d : Deal Key Party)
    (bank : Party) (title : Title Key Party) (t : Moment) :
    d.underClause .withConsent bank title t = .transferred ↔
      d.paired title t = true ∧ d.hasConsent bank t = true := by
  cases p : d.paired title t <;> cases a : d.hasConsent bank t <;> simp [Deal.underClause,p,a]

def Deal.assess [DecidableEq Key] [DecidableEq Party] (d : Deal Key Party)
    (initial : Terms Key Party) (clause : AssignmentClause) (holder : Party)
    (history : MainHistory Key Party) (t : Moment) : Except Issue Finding :=
  if d.instrument != initial.id then .ok .differentInstrument
  else if d.fromParty != holder then .ok .wrongTransferor
  else if d.fromParty = d.toParty then .ok .sameHolder
  else match history.atTime initial t with
    | .error e => .error e
    | .ok title =>
      let finding := d.underClause clause initial.guarantor title t
      if !d.conditionalOnPermission && (finding = .noClause || finding = .needsConsent) then .error .contestedEffect
      else if finding = .transferred && (d.toParty = initial.guarantor || d.toParty = initial.principal) then .error .merger
      else .ok finding

/-- Для положительного решения в деле должен существовать действительный
переход основного требования от того же лица к тому же приобретателю ровно
в момент уступки по гарантии. -/
theorem matchingMoveOfAssessment [DecidableEq Key] [DecidableEq Party] (d : Deal Key Party)
    (g : Terms Key Party) (c : AssignmentClause) (holder : Party) (h : MainHistory Key Party) (t : Moment)
    (ok : d.assess g c holder h t = .ok .transferred) :
    ∃ title m, h.atTime g t = .ok title ∧ title.lastMove = some m ∧
      m.effective = t ∧ m.fromParty = d.fromParty ∧ m.toParty = d.toParty := by
  unfold Deal.assess at ok
  split at ok
  · cases ok
  split at ok
  · cases ok
  split at ok
  · cases ok
  cases hist : h.atTime g t with
  | error e => simp [hist] at ok
  | ok title =>
    simp only [hist] at ok
    split at ok
    · cases ok
    split at ok
    · cases ok
    have success : d.underClause c g.guarantor title t = .transferred := Except.ok.inj ok
    have paired := transferRequiresPairedMove d c g.guarantor title t success
    cases recorded : title.lastMove with
    | none => simp [Deal.paired,recorded,Option.any] at paired
    | some m =>
      refine ⟨title,m,rfl,recorded,?_⟩
      simpa [Deal.paired,recorded,Option.any,and_assoc] using paired

end Obligations.IndependentGuarantee.Cession
