import Audit.RevisedRealization

namespace Obligations.Audit.RevisedBalances
open Consistency Composition SettlementPaths SettlementSeries SettlementReview
open SettlementBook (allowed exactLedger)
open BalanceHistory (BasisWitness Transition)
open PaymentKnowledge (Archive paid extra later inside)
open Surety (Moment)
variable {I : Type} [DecidableEq I]

/-- Два вычислимых свидетеля существования. Между ними допустимы
не обязательно все промежуточные суммы. -/
def endpoint (high : Bool) : BasisRecord → Option Nat
  | .award h reading =>
    match CourtAwardRange.awards h.accrued.amount h.floor reading with
    | .openMinimum => none
    | .interval l u => some (if high then u else l)
  | .filed h => some (min h.collectible (if high then h.upper + h.concurrent else h.lower))
  | .loss h =>
    match h.established with
    | some x => some x.bank
    | none => some (if high then min h.loss h.pockets.bank
      else h.loss - (h.pockets.principal + h.pockets.surety))
  | .charge h =>
    let x := (VariantEnumeration.charge h false).2
    let y := (VariantEnumeration.charge h true).2
    some (if high then max x y else min x y)

theorem bounds (r : BasisRecord) (d : Nat) (ok : fits r d = true) :
    ∃ l u, endpoint false r = some l ∧ endpoint true r = some u ∧
      fits r l = true ∧ fits r u = true ∧ l ≤ d ∧ d ≤ u := by
  cases r with
  | award h reading =>
    cases e : CourtAwardRange.awards h.accrued.amount h.floor reading <;>
      simp [endpoint,fits,e,CourtAwardCandidates.inside] at * <;> omega
  | filed h =>
    simp [endpoint,fits] at *
    omega
  | loss h =>
    cases e : h.established <;> simp [endpoint,fits,e] at * <;> omega
  | charge h =>
    simp [endpoint,fits] at *
    omega

theorem gap (r : BasisRecord) (high : Bool) :
    endpoint high r = none ↔ missing r = true := by
  cases r with
  | award h reading =>
    by_cases small : h.accrued.amount ≤ h.floor <;> by_cases one : h.accrued.amount = 1 <;>
      cases reading <;> simp only [endpoint,CourtAwardRange.awards,small,if_true,if_false] <;> simp [endpoint,missing,CourtAwardRange.awards,small,one] <;> omega
  | loss h => cases e : h.established <;> simp [endpoint,e,missing]
  | _ => simp [endpoint,missing]

theorem endpoint_ok (r : BasisRecord) (a : Date) (ok : Valid (basis r) a) (high : Bool) :
    allowed r (endpoint high r) = true := by
  by_cases openGap : missing r = true
  · rw [(gap r high).mpr openGap]
    exact openGap
  obtain ⟨d,h⟩ := Classical.byContradiction fun no => openGap ((missing_iff r a ok).mpr no)
  obtain ⟨l,u,left,right,lo,hi,_⟩ := bounds r d ((fits_iff _ _ _ ok).mpr h)
  cases high
  · rw [left]; exact lo
  rw [right]; exact hi

variable (old : List Receipt) (xs : Archive I) (rs : I → Date → BasisRecord)
  (choose : Policy I) (a : Date)

theorem joint (high : I → Bool) :
    JointlyRealizable (model old xs rs (fun i => endpoint (high i))) := by
  intro t ok
  apply (exact old xs rs _ t ok).mpr
  exact fun i s h => endpoint_ok _ s (ok.2.2 i s h) _

end Obligations.Audit.RevisedBalances
