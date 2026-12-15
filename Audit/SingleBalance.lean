import Audit.ChainBalance

namespace Obligations.Audit.SingleBalance
open ClaimTransfer GrantBound PriceMaxima PriceBalance PriceObservations ConfirmedCoverage CoverageMultiplicity
open Surety (Moment)
variable {P I : Type} [DecidableEq P] [DecidableEq I]
variable (price : Denominated P I) (cut : Moment)

theorem prior (_no : price.chain.subsequent = []) (g : GrantedPart)
    (ok : price.grant cut = .ok (some g)) (xs : List PricePoint)
    (obs : price.observations cut (some g) = .ok xs) :
    peak cut .prior xs ≤ g.part.lo :=
  ChainBalance.prior price cut g ok xs obs

theorem bounds (_no : price.chain.subsequent = []) (g : GrantedPart)
    (ok : price.grant cut = .ok (some g)) (xs : List PricePoint)
    (obs : price.observations cut (some g) = .ok xs) :
    fits cut g.part xs price.chain.base.claim.quantity :=
  ChainBalance.bounds price cut g ok xs obs

abbrev amount := ChainBalance.amount cut

theorem snapshot (_no : price.chain.subsequent = []) (g : Option GrantedPart)
    (d : Discharge.Duty String P) (ok : price.snapshot cut = .ok (g,d)) :
    ∃ xs, price.observations cut g = .ok xs ∧
      net price.chain.base.claim.quantity (closed d.case cut cut) = amount cut g xs :=
  ChainBalance.snapshot price cut g d ok

end Obligations.Audit.SingleBalance
