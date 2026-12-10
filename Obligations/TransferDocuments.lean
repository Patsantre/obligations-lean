import Obligations.SuccessiveNotice

namespace Obligations.ClaimTransfer
open Surety (Moment)
open IndependentGuarantee.Presentation (CopyForm)
variable {Key Party Item : Type}

inductive Material (Key : Type) where
  | document (id : Key) | information (subject : Key)
  deriving DecidableEq

structure Requirement (Key : Type) where
  material : Material Key
  /-- Если в деле установлено ограничение по форме документа, перечисляются
  допустимые формы. Для сведений проверяется содержание независимо от носителя. -/
  acceptedForms : List CopyForm := []
  deriving DecidableEq

structure Handover (Key Party : Type) where
  right : Key
  deal : Key
  material : Material Key
  fromParty : Party
  toParty : Party
  form : Option CopyForm := none
  /-- Получен пригодный для осуществления права материал, охватывающий
  именно перешедшую часть требования. -/
  coversContents : Bool
  received : Option Moment
  deriving DecidableEq

structure Inventory (Key Party : Type) where
  right : Key
  deal : Key
  requirements : List (Requirement Key)
  handed : List (Handover Key Party) := []
  /-- Для иного законного правопреемства установленное специальным
  правилом лицо, обязанное передать материалы. -/
  statutoryProvider : Option Party := none

structure SupplyAct (Key : Type) where
  right : Key
  deal : Key
  quantity : Nat
  material : Material Key
  deriving DecidableEq

def Handover.fulfils [DecidableEq Key] [DecidableEq Party] (r : Handover Key Party)
    (p : Proposal Key Party) (provider : Party) (need : Requirement Key) (cut : Moment) : Bool :=
  r.right = p.move.right && r.deal = p.id && r.material = need.material &&
    r.fromParty = provider && r.toParty = p.move.toParty && r.coversContents &&
    r.received.any (fun time => !cut.before time) && match r.material with
      | .information _ => true
      | .document _ => r.form.any (fun form => need.acceptedForms.isEmpty || need.acceptedForms.contains form)

private def Requirement.normalized (need : Requirement Key) : Requirement Key :=
  match need.material with
  | .information _ => {need with acceptedForms := []}
  | .document _ =>
    let forms := [CopyForm.original,.copy,.certifiedCopy].filter need.acceptedForms.contains
    {need with acceptedForms := if forms.length = 3 then [] else forms}

/-- Перечень нужных документов и значимых сведений установлен по этому
требованию. Вид копии здесь определяется условиями конкретной передачи.
Выводим только остающиеся обязанности между кредиторами. -/
def Inventory.outstanding [DecidableEq Key] [DecidableEq Party] [DecidableEq Item]
    (inventory : Inventory Key Party) (chain : Series Key Party Item) (cut : Moment) :
    Except Issue (List (Obligation Party (SupplyAct Key))) := do
  if inventory.right != chain.base.claim.id then return []
  let some step ← chain.stageFor inventory.deal cut | return []
  if !step.finding.passes then return []
  let p := step.proposal
  let provider ← match p.route with
    | .byLaw .suretyPayment _ | .byLaw .insurancePayment _ => pure p.move.fromParty
    | .byLaw .. => match inventory.statutoryProvider with | some who => pure who | none => throw .specialLaw
    | _ => pure p.move.fromParty
  let needs := (inventory.requirements.map Requirement.normalized).eraseDups
  if (needs.map Requirement.material).eraseDups.length != needs.length then throw .conflict
  let mut duties := []
  for need in needs do
    if !inventory.handed.any (fun r => r.fulfils p provider need cut) then
      duties := ⟨provider,p.move.toParty,.perform ⟨p.move.right,p.id,step.quantity,need.material⟩⟩ :: duties
  return duties.reverse

end Obligations.ClaimTransfer
