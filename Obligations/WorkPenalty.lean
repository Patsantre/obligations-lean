import Obligations.PenaltyRecovery

namespace Obligations.Damages.PenaltyRecovery
open Surety (Moment)
variable {Key Party Item : Type}

/-- Денежная база определяется условием о санкции за просрочку работ. -/
inductive WorkBase where
  | fixed (amount : Nat)
  | unfinished (pricePerUnit : Nat)

structure WorkSanction (Key : Type) where
  currency : Key
  base : WorkBase
  law : Option Penalty.Statutory := none
  clause : Option (Penalty.Clause Key) := none
  /-- Например, день досрочного прекращения, если за этот день пеня ещё
  начисляется. Граница относится к содержанию применимой санкции. -/
  lastDay : Option Nat := none
  review : Option Review := none
  rounding : CurrencyClause.Rounding := .exact

/-- В каждый день просрочки берём незавершённый объём на начало дня.
Приёмка в течение дня уменьшает базу со следующего дня. Основания
ответственности за эпизод и отдельные дни задаются по фактам дела. -/
def work [DecidableEq Key] [DecidableEq Party] [DecidableEq Item]
    (c : ContractTransfer.Case Key Party Item) (f : File Key Party) (sanction : WorkSanction Key)
    (terms : Option (Terms Key Party)) (choices : Choices Key Party) (cut asOf : Moment)
    (responsibility : Ref Key Party → Penalty.Liability) (daily : Nat → Penalty.Liability) :
    Except (SourceIssue Key) (Balances Key) := do
  if f.ref.contract != c.source.contract || sanction.currency != f.market.currency then throw .identity
  let historical ← workDelay c f.ref.duty f.ref.episode cut asOf responsibility
  if !(← (f.actionable historical cut asOf).mapError SourceIssue.damages) then return .payable (.ok 0) (.ok 0)
  let r := f.ref
  let last := min cut.day (sanction.lastDay.getD cut.day)
  let mut bases := []
  for day in [r.occurred.day:last+1] do
    let opening : Moment := ⟨day,0⟩
    let snapshot ← (c.statement opening asOf).mapError SourceIssue.contract
    let some line := snapshot.duties.find? (·.id == r.duty) | throw .identity
    let units := line.remaining + (line.credited.foldl (fun n x => if x.1 == opening then n+x.2 else n) 0)
    if units == 0 then break
    let same := match line.mode with
      | some .originalOnly => c.source.leaving == r.debtor
      | some .replacement => c.agreement.ref.incoming == r.debtor
      | _ => false
    if !same then throw .subsequentTransfer
    let amount := match sanction.base with | .fixed n => n | .unfinished rate => units*rate
    bases := (day,amount) :: bases
  let i : Penalty.Incident Key Party := ⟨r.duty,r.debtor,r.creditor,.contract,bases.lookup,daily⟩
  let a : Accrual Key Party := {
    ref := r,currency := sanction.currency,incident := i,law := sanction.law,clause := sanction.clause,
    throughDay := sanction.lastDay.getD cut.day,review := sanction.review,rounding := sanction.rounding}
  (assess f historical a terms choices cut asOf).mapError SourceIssue.damages

end Obligations.Damages.PenaltyRecovery
