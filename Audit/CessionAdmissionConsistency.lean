import Obligations.CessionAdmission
import Obligations.Consistency

namespace Obligations.Audit.CessionAdmissionConsistency
open ClaimTransfer ClaimTransfer.Admission Consistency
open Surety (Moment)

/-- Три различных участника одной сделки. Остаток произвольный положительный.
Согласие должника, если дано, относится к данной уступке. -/
structure History where
  balanceLessOne : Nat
  hasProhibition : Bool
  consented : Bool

private def deal (h : History) : Case Nat Nat Unit :=
  let t : Moment := ⟨1,0⟩
  let c : Claim Nat Nat Unit := ⟨0,0,1,(),h.balanceLessOne+1,true,.ordinary⟩
  let p : Proposal Nat Nat := {id := 1,move := ⟨0,0,1,2,t⟩,route := .agreement true true,
                                consent := if h.consented then some ⟨1,0,2,t⟩ else none}
  {ledger := {claim := c,opening := ⟨0,0⟩,completeThrough := t,proposal := p}
   covenant := if h.hasProhibition then .prohibition else .none}

private def atTransfer (h : History) : Except Problem (Finding × Nat × Nat × Nat) := do
  let t := (deal h).ledger.proposal.move.effective
  let f ← (deal h).fileThrough t t
  let s ← (f.atTime t).mapError Problem.core
  return (s.finding,s.holder,s.holderBalance,s.discharged)

theorem monetary_title (h : History) :
    atTransfer h = .ok (.passed,2,h.balanceLessOne+1,0) ∧
    ((deal h).review ⟨1,0⟩).map Review.covenantBroken = .ok (h.hasProhibition && !h.consented) := by
  let t : Moment := ⟨1,0⟩
  let f := (deal h).ledger
  let actual := {f with terms := {f.terms with contractualRestriction := h.hasProhibition}}
  have approved : (deal h).fileThrough t t = .ok actual := by
    obtain ⟨n,ban,consent⟩ := h
    cases ban <;> cases consent <;> rfl
  have review : ((deal h).review t).map Review.covenantBroken = .ok (h.hasProhibition && !h.consented) := by
    obtain ⟨n,ban,consent⟩ := h
    cases ban <;> cases consent <;> rfl
  refine ⟨?_,review⟩
  change (do
    let doc ← (deal h).fileThrough t t
    let s ← (doc.atTime t).mapError Problem.core
    return (s.finding,s.holder,s.holderBalance,s.discharged)) = _
  rw [approved]
  obtain ⟨n,ban,consent⟩ := h
  cases ban <;> cases consent <;>
    simp [actual,f,t,deal,File.atTime,File.includesMove,File.paymentRows,rowsThrough,File.move,
      Account.opening,Scope.divide,Portion.resolve,Proposal.atTime,Proposal.consented,Route.established,
      Division.forDestination,Account.afterAcquisition,Account.holderBalance,Finding.passes,
      Finding.protectsAssignorNotice,Surety.Moment.before,pure,Except.pure,bind,Except.bind,Except.mapError,
      Option.any] <;> rfl

inductive Fact where
  | title (v : Except Problem (Finding × Nat × Nat × Nat))
  | breach (v : Except Problem Bool)

def model : Model History Unit Unit Unit Fact ((Finding × Nat × Nat × Nat) × Bool) where
  admissible _ := True
  possible a o := o.1 = (.passed,2,a.history.balanceLessOne+1,0) ∧
    (o.2 = true ↔ a.history.hasProhibition = true ∧ a.history.consented = false)
  derives a _ _ result := match result with
    | .title v => atTransfer a.history = v
    | .breach v => ((deal a.history).review ⟨1,0⟩).map Review.covenantBroken = v
  satisfies o _ result := match result with
    | .title v => .ok o.1 = v
    | .breach v => .ok o.2 = v
  gap _ _ := False

theorem cession_realizable : JointlyRealizable model := by
  intro a _
  let h := a.history
  refine ⟨((.passed,2,h.balanceLessOne+1,0),h.hasProhibition && !h.consented),⟨rfl,?_⟩,?_⟩
  · simp
  · intro _ _ f rule
    cases f with
    | title _ => exact (monetary_title h).1.symm.trans rule
    | breach _ => exact (monetary_title h).2.symm.trans rule

theorem cession_compatible : Compatible model := joint_implies_compatible _ cession_realizable

end Obligations.Audit.CessionAdmissionConsistency
