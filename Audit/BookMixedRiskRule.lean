import Obligations.Responsibility
namespace Obligations.Audit.BookMixedRisk
open Damages CreditorConduct Responsibility
open Surety (Moment)
open ClaimTransfer.Statutory (Evidence)
variable {K P A : Type} [DecidableEq K] [DecidableEq P]
set_option maxHeartbeats 1500000
set_option maxRecDepth 8192

theorem compareAwards (x y : Case K P) (f : File K P) (cut known : Moment) (pay : K → Nat → A)
    (same : x.fileAt f known = y.fileAt f known)
    (fault : x.decide f.ref.occurred known = .culpable)
    (strict : y.decide f.ref.occurred known = .businessRisk) :
    x.award f (some f.ref) cut known pay = y.award f (some f.ref) cut known pay := by
  simp only [Case.award,same,Option.map,fault,strict]
  rfl

theorem uncapped (x y : Case K P) (f : File K P) (cut known : Moment) (pay : K → Nat → A)
    (left : x.ref = f.ref) (right : y.ref = f.ref)
    (full : f.limit = .full) (terms : f.limitTerms = none)
    (fault : x.decide f.ref.occurred known = .culpable)
    (strict : y.decide f.ref.occurred known = .businessRisk) :
    x.award f (some f.ref) cut known pay = y.award f (some f.ref) cut known pay := by
  apply compareAwards x y f cut known pay _ fault strict
  simp [Case.fileAt,full,terms,left,right]

end Obligations.Audit.BookMixedRisk
