import Obligations.Discharge

/-! Сарбаш, гл. 6, § 11, с. 329–332. Публичный запрет определённого
предоставления, прекращение по ст. 417 и его возможное восстановление. -/
namespace Obligations.PublicAct
open Discharge
open ClaimTransfer.Statutory (Evidence)
open Surety (Moment)
open Damages (Issue)
variable {Party Act : Type}
abbrev Key (Party : Type) := Target String Party

inductive Authority where | state | municipal deriving DecidableEq
structure Issuer (Party : Type) where
  authority : Authority
  organ : Party
  /-- Публично-правовое образование, за счёт которого возмещаются убытки. -/
  entity : Party
  deriving DecidableEq

inductive Lifting where | repealed | invalidated deriving DecidableEq
structure Lift where
  kind : Lifting
  effective : Moment
  dulyLifted : Evidence
  deriving DecidableEq

structure Refusal (Party : Type) where
  act : String
  creditor : Party
  addressedTo : Party
  issued : Moment
  delivery : UnilateralExercise.Delivery
  order : Nat
  reasonableFrom : Moment
  reasonableUntil : Moment
  effectiveDeclaration : Evidence
  deriving DecidableEq

structure Ban (Party : Type) where
  id : String
  issuer : Issuer Party
  target : Key Party
  extent : Extent := .whole
  issued : Moment
  starts : Moment
  binding : Evidence
  /-- Запрещено именно согласованное предоставление в указанном объёме. -/
  prevents : Evidence
  /-- Остался законный способ произвести то же исполнение должником либо третьим лицом. -/
  legalAlternative : Evidence
  causedByDebtorWrong : Evidence
  lift : Option Lift := none
  agreementExcludesRevival : Evidence
  natureExcludesRevival : Evidence
  refusal : Option (Refusal Party) := none
  deriving DecidableEq

inductive Status where
  | unaffected | extinguished | retainedForWrongdoing | restored | prohibitionLifted
  | excludedByTermsOrNature | creditorRefused
  deriving DecidableEq

structure Assessment where
  status : Status
  /-- Период прекращения обязанности и период запрета исполнения могут отличаться. -/
  legal : Option (Delay.Interruption String) := none
  inKind : Option (Delay.Interruption String) := none

private def known (id : String) (e : Option Bool) : Except (Issue String) Bool :=
  e.elim (.error (.factNeeded id)) pure

private def Ban.impact (a : Ban Party) (asOf : Moment) :=
  Delay.together [a.binding.atTime asOf,a.prevents.atTime asOf,(a.legalAlternative.atTime asOf).map (!·)]

private def Ban.refused [DecidableEq Party] (a : Ban Party) (asOf : Moment) : Except (Issue String) Bool := do
  let some n := a.refusal | return false
  if n.act != a.id || n.creditor != a.target.creditor || n.addressedTo != a.target.debtor then return false
  let some day := n.delivery.day | return false
  let received := Moment.mk day n.order
  if asOf.before received then return false
  if received.before n.issued || n.reasonableUntil.before n.reasonableFrom then throw .chronology
  if n.issued.before a.starts || received.before n.reasonableFrom || n.reasonableUntil.before received then return false
  known a.id (n.effectiveDeclaration.atTime asOf)

def Ban.assess [DecidableEq Party] (a : Ban Party) (base : Book String Party) (cut asOf : Moment) :
    Except (Issue String) Assessment := do
  if asOf.before cut || a.starts.before a.issued then throw .chronology
  if cut.before a.starts then return ⟨.unaffected,none,none⟩
  if !(← known a.id (a.impact asOf)) then return ⟨.unaffected,none,none⟩
  let d ← base.findDuty a.target
  if a.starts.before d.case.schedule.opens then throw .chronology
  let scope ← d.range a.extent
  let mut resumes := none
  if let some lift := a.lift then
    if lift.effective.before a.starts then throw .chronology
    if !cut.before lift.effective then
      if ← known a.id (lift.dulyLifted.atTime asOf) then resumes := some lift.effective
  let window : Delay.Interruption String := {id := a.id, part := scope, starts := a.starts, resumes}
  if ← known a.id (a.causedByDebtorWrong.atTime asOf) then
    return ⟨if resumes.isSome then .prohibitionLifted else .retainedForWrongdoing,none,some window⟩
  if resumes.isNone then return ⟨.extinguished,some window,some window⟩
  let noRevival := Discharge.anyOf [a.agreementExcludesRevival.atTime asOf,a.natureExcludesRevival.atTime asOf]
  if noRevival == some true then
    let final := {window with resumes := none, revivalExcluded := true}
    return ⟨.excludedByTermsOrNature,some final,some final⟩
  if ← a.refused asOf then
    let final := {window with resumes := none, revivalExcluded := true}
    return ⟨.creditorRefused,some final,some final⟩
  if noRevival == none then throw (.factNeeded a.id)
  return ⟨.restored,some window,some window⟩

theorem legal_alternative [DecidableEq Party] (a : Ban Party) (book : Book String Party)
    (cut asOf : Moment) (clock : asOf.before cut = false) (order : a.starts.before a.issued = false)
    (allowed : a.legalAlternative.atTime asOf = some true) :
    a.assess book cut asOf = .ok ⟨.unaffected,none,none⟩ := by
  cases starts : cut.before a.starts <;>
    simp [Ban.assess,clock,order,starts,Ban.impact,allowed,Delay.together,known,
      bind,Except.bind,pure,Except.pure] <;> rfl

structure Result (Party : Type) where
  legal : Book String Party
  performance : Book String Party
  assessments : List (String × Status)
  cut : Moment
  asOf : Moment

private def attach [DecidableEq Party] (book : Book String Party) (key : Key Party)
    (window : Option (Delay.Interruption String)) : Except (Issue String) (Book String Party) := do
  let some w := window | return book
  let d ← book.findDuty key
  let old := d.case.interruptions
  if old.any (fun x => x.id == w.id && x != w) then throw (.conflictingEntry w.id)
  let duty := {d with case := {d.case with interruptions := (w :: old).eraseDups}}
  return {book with duties := book.duties.map (fun x => if x.target == key then duty else x)}

/-- Оба среза используют те же графики, платежи, акты приёмки и независимые
основания прекращения. Пересекающиеся запреты одной части действуют совместно. -/
def project [DecidableEq Party] (base : Book String Party) (acts : List (Ban Party)) (cut asOf : Moment) :
    Except (Issue String) (Result Party) := do
  if asOf.before cut then throw .chronology
  let mut legal := base.throughDate cut
  let mut performance := legal
  let mut assessments := []
  for a in (acts.filter (fun a => !cut.before a.issued)).eraseDups do
    if assessments.lookup a.id != none then throw (.conflictingEntry a.id)
    let effect ← a.assess base cut asOf
    legal ← attach legal a.target effect.legal
    performance ← attach performance a.target effect.inKind
    assessments := (a.id,effect.status) :: assessments
  return ⟨legal,performance,assessments.reverse,cut,asOf⟩

/-- В успешно построенных книгах статус единственного изданного акта взят
из оценки того же акта по исходной книге на те же даты. -/
theorem projected_single [DecidableEq Party] (base : Book String Party) (a : Ban Party)
    (cut seen : Moment) (issued : cut.before a.issued = false)
    (built : project base [a] cut seen = .ok result) :
    ∃ effect, a.assess base cut seen = .ok effect ∧
      result.assessments = [(a.id,effect.status)] ∧ result.cut = cut ∧ result.asOf = seen := by
  simp [project,issued,List.filter,List.eraseDups,List.eraseDups.loop,List.forIn,List.forIn.loop,
    List.lookup,bind,Except.bind,pure,Except.pure,throw,MonadExceptOf.throw] at built
  repeat' first | split at built | contradiction
  cases built
  rename_i checked
  cases eq : a.assess base cut seen with
  | error err => simp [eq] at checked
  | ok effect =>
    cases legal : attach (base.throughDate cut) a.target effect.legal <;>
      cases perf : attach (base.throughDate cut) a.target effect.inKind <;> simp [eq,legal,perf] at checked
    cases checked
    exact ⟨effect,rfl,rfl,rfl,rfl⟩

/-- Оценка убытков от незаконного запрета. Отмена акта сама по себе не
устанавливает его незаконность, размер расходов или причинную связь. -/
def Ban.treasuryAward [DecidableEq Party] (a : Ban Party) (base : Book String Party) (claimant : Party)
    (unlawful : Evidence) (file : Damages.File String Party) (cut asOf : Moment) (pay : String → Nat → Act) :
    Except (Issue String) (Damages.Award Party Act) := do
  let k := a.target
  if claimant != k.creditor && claimant != k.debtor then throw .scope
  let ref := Damages.Ref.mk k.contract k.duty a.id a.issuer.entity claimant a.starts
  if file.ref != ref then throw .scope
  if a.starts.before a.issued || asOf.before cut then throw .chronology
  let d ← base.findDuty k
  let portion ← d.range a.extent
  let mut liable := false
  if !cut.before a.starts then
    let facts := Delay.together [a.impact asOf,unlawful.atTime asOf]
    if facts != some false then
      if a.starts.before d.case.schedule.opens then throw .chronology
      let h ← base.history k a.starts asOf
      let openUnits := (← h.position portion a.starts asOf).outstanding
      if openUnits > 0 then liable ← known a.id facts
  file.award (some ⟨ref,if liable then .liable else .excused⟩) cut asOf pay

end Obligations.PublicAct
