import Obligations.CoverDamages
import Obligations.Consistency

namespace Obligations.Audit.CoverPriceConsistency
open Damages Damages.Cover Consistency
open Surety (Moment)

structure History (K P : Type) where
  breach : Breach K P
  lot : Lot K
  counterparty : P
  reference : K
  covered : Nat
  dealPrice : Nat
  spot : Nat
  ending : Moment

variable [DecidableEq K] [DecidableEq P]

private def supported (h : History K P) (cut known : Moment) : Prop :=
  h.breach.liability = .liable ∧ h.counterparty ≠ h.breach.ref.creditor ∧ h.counterparty ≠ h.breach.ref.debtor ∧
  h.ending.before h.breach.ref.occurred = false ∧ cut.before h.ending = false ∧ known.before cut = false ∧
  h.covered ≤ h.lot.units ∧ 0 < h.lot.units

private def ending (h : History K P) : Ending K P :=
  ⟨h.breach.ref,h.ending,h.ending,.decided true h.ending⟩

private def prices (h : History K P) (cut : Moment) : Prices K P :=
  let fact := ClaimTransfer.Statutory.Evidence.decided true h.ending
  let d : Deal K P := ⟨h.breach.ref,h.reference,
    if h.lot.side == .buy then h.breach.ref.creditor else h.counterparty,
    if h.lot.side == .buy then h.counterparty else h.breach.ref.creditor,
    h.ending,h.ending,fact,fact,h.lot.item,h.lot.currency,h.covered,h.dealPrice⟩
  {completeThrough := cut,deals := if h.covered = 0 then [] else [d],
   spots := [⟨h.lot.item,h.lot.place,h.lot.currency,h.ending,h.ending,h.spot⟩]}

private def expected (h : History K P) (method : Method) : Except (Issue K) Result :=
  if method == .current && h.covered > 0 then .error .replacementExists else
  let market := if method == .deals false then 0 else h.lot.units-h.covered
  let contract := (h.covered + market)*h.lot.price
  let value := h.covered*h.dealPrice + market*h.spot
  let loss := match h.lot.side with | .buy => value-contract | .sell => contract-value
  .ok ⟨h.lot.units,h.covered,market,contract,value,0,loss,0⟩

theorem difference_result (h : History K P) (method : Method) (cut known : Moment)
    (valid : supported h cut known) :
    difference h.breach (ending h) h.lot (prices h cut) method cut known = expected h method := by
  obtain ⟨liable,sc,sd,chron,done_,clock,amount,units⟩ := valid
  have self (t : Moment) : t.before t = false := by simp [Moment.before]
  have seen : known.before h.ending = false := by simp [Moment.before] at done_ clock ⊢; omega
  have exceeds : ¬ h.lot.units < h.covered := by omega
  have pos : h.lot.units ≠ 0 := by omega
  cases method with
  | current | deals _ =>
    all_goals first | rename_i useMarket; cases useMarket | skip
    all_goals cases side : h.lot.side <;> by_cases zero : h.covered = 0 <;>
      simp [difference,ending,prices,expected,side,zero,sc,sd,chron,done_,clock,amount,units,exceeds,pos,
        liable,self,seen,Prices.spot,List.filter,List.eraseDups,List.eraseDups.loop,ClaimTransfer.Statutory.Evidence.atTime,List.forIn,List.forIn.loop,
        Option.elim,pure,Except.pure,bind,Except.bind] <;>
      first | (intro exhausted; simp [exhausted]) | simp [Nat.pos_of_ne_zero zero]

private theorem allocation (h : History K P) (m : Method) (r : Result) (bound : h.covered ≤ h.lot.units)
    (report : expected h m = .ok r) :
    r.coveredByDeal = h.covered ∧ r.coveredByDeal + r.coveredByMarket ≤ h.lot.units ∧
    (m ≠ .deals false → r.coveredByDeal + r.coveredByMarket = h.lot.units) := by
  unfold expected at report
  split at report
  · contradiction
  · cases report
    cases m with
    | current => simp [Nat.add_sub_of_le bound]
    | deals useMarket => cases useMarket <;> simp [bound,Nat.add_sub_of_le bound]

inductive Finding (K : Type) where
  | report (r : Except (Issue K) Result)
  | concrete (units : Nat)
  | loss (amount : Nat)

def model (K P : Type) [DecidableEq K] [DecidableEq P] :
    Model (History K P) Unit Unit Method (Finding K) (Method → Except (Issue K) Result) where
  admissible a := supported a.history a.cut a.knownThrough
  possible a o := let h := a.history
    o = expected h ∧ ∀ m r, o m = .ok r → r.coveredByDeal = h.covered ∧
      r.coveredByDeal + r.coveredByMarket ≤ h.lot.units ∧
      (m ≠ .deals false → r.coveredByDeal + r.coveredByMarket = h.lot.units)
  derives a _ m f := let h := a.history
    let report := difference h.breach (ending h) h.lot (prices h a.cut) m a.cut a.knownThrough
    match f with
    | .report v => v = report
    | .concrete n => ∃ r, report = .ok r ∧ n = r.coveredByDeal
    | .loss amount => ∃ r, report = .ok r ∧ amount = r.difference
  satisfies o m f := match f with
    | .report v => v = o m
    | .concrete n => ∃ r, o m = .ok r ∧ n = r.coveredByDeal
    | .loss amount => ∃ r, o m = .ok r ∧ amount = r.difference
  gap _ _ := False

theorem cover_realizable : JointlyRealizable (model K P) := by
  intro a valid
  refine ⟨expected a.history,⟨rfl,fun m r => allocation a.history m r valid.2.2.2.2.2.2.1⟩,?_⟩
  intro _ m f rule
  have report := difference_result a.history m a.cut a.knownThrough valid
  cases f with
  | report v => exact rule.trans report
  | concrete n | loss n =>
    obtain ⟨r,raw,eq⟩ := rule
    exact ⟨r,report.symm.trans raw,eq⟩

theorem cover_compatible : Compatible (model K P) := joint_implies_compatible _ cover_realizable

end Obligations.Audit.CoverPriceConsistency
