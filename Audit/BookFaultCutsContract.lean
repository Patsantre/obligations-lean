import Audit.BookFaultCutsFile
namespace Obligations.Audit.BookFaultCuts
open Damages BookMixedRisk
open Surety (Moment)
open ClaimTransfer.Statutory (Evidence)
set_option maxHeartbeats 1000000
set_option maxRecDepth 8192
set_option quotPrecheck false

open BookPointLoss (indemnity date)
open Indemnity (ContractKind)

theorem eligible (k : ContractKind) :
    (indemnity k).covered (date 6) (date 10) = .ok true ↔ k ≠ .other := by
  rw [BookPointLoss.individual,Except.ok.injEq,decide_eq_true_eq]

theorem separate (k : ContractKind) :
    (indemnity k).awarded (date 6) (date 10) =
      (indemnity k).contractAmount (date 6) (date 10) :=
  BookPointLoss.noOrder _ _ _ rfl

def victim := indemnity .participationInterest
def transfer (x : ClaimTransfer.File Nat Nat Nat) (n m : Nat) :=
  let f := BookMixedRisk.file BookMixedRisk.shared 2600 n m
  let z := Indemnity.ThirdPartyClaim.mk victim.event.ref f.ref 17 yes yes
  victim.transfers z f (some ⟨f.ref,.liable⟩) x [] (date 6) (date 10)

theorem noThird (x : ClaimTransfer.File Nat Nat Nat) (n m : Nat) :
    transfer x n m = .error .scope := by
  unfold transfer
  exact BookPointLoss.third _ _ _ _ _ _ _ _ (.inr rfl)

theorem distinction :
    BookIndemnify.calculate true 40 80 .pending = .ok 80 ∧
    BookIndemnify.calculate false 40 80 .pending = .error (.loss "B") ∧
    BookIndemnify.calculate false 80 80 .pending = .ok 80 := BookIndemnify.contrast

end Obligations.Audit.BookFaultCuts
