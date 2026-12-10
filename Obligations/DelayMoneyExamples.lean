import Obligations.DelayMoney

namespace Obligations.DelayMoneyExamples
open Delay Damages
open Surety (Moment)
open Subsidiary (Portion)
open ClaimTransfer.Statutory (Evidence)

private def t (day : Nat) (order := 0) : Moment := ⟨day,order⟩
private def loan : Security.Installments String String :=
  ⟨"возврат займа","заёмщик","заимодавец",1,365000,[⟨10,365000⟩],by decide,[⟨16,365000⟩]⟩
private def original : Case String String := {
  schedule := Schedule.ofInstallments "заём" "просрочка возврата" loan 11 (t 31)}
private def rates : DefaultInterest.Rates String := {
  depositsFrom := 1,keyFrom := 2,ruble := "рубль",year := fun _ => .common,
  deposits := fun _ _ _ => none,keyRate := fun _ => some 500}
private def account := DefaultInterest.ofInstallments "заём" "просрочка возврата" "рубль" "ЦФО" loan 11
  (t 31) rates (fun _ => .liable)
private def yes : Evidence := .decided true (t 1)
private def details (part : Portion) : Barrier String String := {
  ref := original.schedule.ref,id := "реквизиты",actor := loan.creditor,receivesAs := .creditor,
  part,starts := t 12,established := yes,ends := some (t 15,yes),
  ground := .missingAct (.agreement "расчёты переводом") yes yes,
  otherwiseAble := yes,preventsPerformance := yes}
private def withBarrier (x : Barrier String String) := {original with barriers := [x]}
private def allDebt := details original.whole
private def held := withBarrier allDebt
private def part := withBarrier (details ⟨0,146000⟩)

private def late (c : Case String String) (a := account) (day := 16) := do
  let bound ← c.bindAccount a
  let v ← bound.accrued (t day 24) (t 30)
  return (v.amount,v.firstCharged,v.lastCharged)
private def useCharge (_ base : Nat) : Except (Issue String) CurrencyClause.Nominal :=
  .ok (InterestForUse.dailyAmount base 1000 .common)
private def use (c : Case String String) (fromDay := 10) (throughDay := 16) :=
  c.useInterest fromDay throughDay (t 30) useCharge
private def penalty (c : Case String String) (fine := 0) := do
  let i ← c.penaltyIncident account.incident (t 16 24) (t 30)
  let law : Penalty.Statutory := ⟨{fine,dailyBps := 10},false⟩
  return (i.accrued (some law) none ⟨11,some 16⟩ 16).map (Option.map Penalty.Accrued.amount)
private def balance (c : Case String String) (atTime : Moment) :=
  (c.position c.whole atTime (t 30)).map (·.outstanding)

example :
    late original = .ok (300,some 11,some 16) ∧ late held = .ok (150,some 11,some 16) ∧
    late part = .ok (240,some 11,some 16) ∧ use original = .ok 600 ∧ use held = .ok 300 ∧
    use part = .ok 480 ∧ penalty original = .ok (.ok (some 2190)) ∧
    penalty held = .ok (.ok (some 1095)) ∧ penalty part = .ok (.ok (some 1752)) ∧
    balance held (t 14 24) = .ok 365000 ∧ balance held (t 16) = .ok 365000 ∧
    balance held (t 16 24) = .ok 0 := by repeat' first | apply And.intro | rfl

private def startBlocked := withBarrier {allDebt with starts := t 11}
private def alwaysBlocked := withBarrier {allDebt with starts := t 11,ends := none}
private def unable := withBarrier {allDebt with otherwiseAble := .decided false (t 1)}
private def unsettled := withBarrier {allDebt with otherwiseAble := .pending}
private def knowsRateOnPayableDays := {account with rates := {rates with
  keyRate := fun day => if 12 ≤ day && day < 15 then none else some 500}}
private def early := withBarrier {allDebt with starts := t 8,ends := some (t 11,yes)}
private def capable (c : Case String String) (day : Nat) := do
  let a ← c.bindAccount account
  a.responsible day (t 30)

example :
    late startBlocked = .ok (100,some 15,some 16) ∧ capable startBlocked 13 = .ok false ∧
    capable startBlocked 16 = .ok true ∧ late alwaysBlocked = .ok (0,none,none) ∧
    penalty alwaysBlocked 500 = .ok (.ok (some 0)) ∧
    late unable = .ok (300,some 11,some 16) ∧ use unable = .ok 600 ∧
    late unsettled = .error (.responsibility 12) ∧ use unsettled = .error .interestEvidence ∧
    late held knowsRateOnPayableDays = .ok (150,some 11,some 16) ∧
    late early account 10 = .ok (0,none,none) ∧ use early 7 10 = .ok 0 ∧
    use original 7 10 = .ok 300 := by repeat' first | apply And.intro | rfl

private def redundant := {held with barriers := [allDebt,
  {allDebt with id := "второе основание",part := ⟨100000,200000⟩,otherwiseAble := .pending}]}
private def other := {account with ref := {account.ref with episode := "иной эпизод"}}
example :
    late redundant = .ok (150,some 11,some 16) ∧ use redundant = .ok 300 ∧
    late original other = .error .scope ∧
    late held {account with incident := {account.incident with breachOn := fun _ => some 1}} = .error .scope := by
  repeat' first | apply And.intro | rfl

end Obligations.DelayMoneyExamples
