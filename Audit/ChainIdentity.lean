import Audit.MoveReplay

namespace Obligations.Audit.ChainIdentity
open ClaimTransfer GrantBound LedgerGrid
open Surety (Moment)
variable {P I : Type} [DecidableEq P] [DecidableEq I]
variable (price : Denominated P I) (cut : Moment)

theorem stable (s : State price.chain) (short : price.chain.lastMoveState cut = .ok s) :
    LastWindow.stable price cut := by
  intro ps full last endAt
  unfold Series.lastMoveState at short
  rw [full,FileFlow.ok_bind] at short
  have state : (before price last.proposal.move.effective).atTime last.proposal.move.effective = .ok s := by
    simpa only [endAt] using short
  rw [eq_compute] at state
  unfold compute at state
  obtain ⟨qs,ok,_⟩ := (FileFlow.bind_ok ..).mp state
  have same : price.chain.movesThrough last.proposal.move.effective = .ok qs := ok
  rw [MoveReplay.sameMoves price.chain cut ps qs last full endAt same]
  exact same

theorem reconcile (s b : State price.chain) (short : price.chain.lastMoveState cut = .ok s)
    (long : price.chain.atTime cut = .ok b) (nonempty : s.stages ≠ []) :
    b.stages = s.stages ∧ AccountFlow.Paid s.account b.account :=
  LastWindow.reconcile price cut s b (stable price cut s short) short long nonempty

theorem amount (g : GrantedPart) (xs : List PricePoint) (b : State price.chain)
    (grant : price.grant cut = .ok (some g)) (obs : price.observations cut (some g) = .ok xs)
    (long : price.chain.atTime cut = .ok b) :
    PriceMaxima.peak cut .identity xs = b.account.byIdentity ∧
      (0 < b.account.byIdentity → b.account.holderBalance = 0) := by
  obtain ⟨s,h,_⟩ := IdentityPeak.exactAmount price cut g xs grant obs
  exact LastWindow.identity price cut g xs b (stable price cut s h) grant obs long

end Obligations.Audit.ChainIdentity
