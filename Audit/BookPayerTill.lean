import Audit.BookPayerHistory
namespace Obligations.Audit.BookPayer
open Consistency Composition

open RecipientPayment PaymentAllocation ThirdPartyPayment ThirdPartyConsistency
open PaymentComponents BookReceipt PerformanceCostConsistency
variable {K P I : Type} {s : Sales K P I} {t : Tender s}

open BookFill BookFill.ChargeTests BookReadings SubstitutePerformance
set_option maxRecDepth 8192
set_option maxHeartbeats 3500000

variable {B : Type} [DecidableEq P] [DecidableEq B] (u : Till P B)

def historyAt := (BookCash.history u.file u.cash u.before).toFile.toHistory

theorem at_counter (terms : BookReadings.Terms) (r : Profile)
    (y : Block.values (tillBlock u)) (h : Block.solved terms r (tillBlock u) (tillSource u) y) :
    (y .payer).sellerPrincipal = (holdings (historyAt u) (cashRoute u) (fileAt u).cut.day).original ∧
    (y .payer).acquiredPrincipal = (holdings (historyAt u) (cashRoute u) (fileAt u).cut.day).performer ∧
    (y .payer).payerPosition = payerClaim (historyAt u).payment (y .payer).acquiredPrincipal := by
  let m := BookCash.assessment u.file u.cash u.before
  have eq := ThirdPartyReceipt.third_exact
    (⟨m.history.toFile,m.cut,m.cut,()⟩ : Assessment _ Unit) rfl (y .payer) (h .payer)
  have credit_eq : credit (cashRoute u) (fileAt u).cut.day (BookCash.target u.cash u.before) =
      ThirdPartyReceipt.gross m.history.toFile :=
    single (fileAt u).cut.day u.cash.tender u.cash.handover
  unfold holdings
  rw [credit_eq]
  refine ⟨eq,?_,(h .payer).1.1⟩
  exact (h .payer).1.2.2.1.trans
    (congrArg (acquired u.cash.basis (ThirdPartyReceipt.initial m.history.toFile).principal) eq)

variable (z : Block.values (tillBlock counter))
def payerReport :=
  (∃ os : Nat → Outcome String Nat, (os 3) = z .payer ∧
    ∀ k, Witness paymentModel (entry (historyAt counter) (cashRoute counter) k) (os k)) ∧
  ∀ fund, let q := PrincipalShares.mk (z .payer).sellerPrincipal (z .payer).acquiredPrincipal
    (q.recover fund).toOriginal = min fund 2000 ∧
    (q.recover fund).toPerformer = min 1000 (fund - 2000) ∧
    (q.recover fund).unused = fund - 3000

theorem payer_exact (h : Block.solved ⟨none,.prohibited⟩ sarbash (tillBlock counter)
    (tillSource counter) z) : payerReport z := by
  obtain ⟨os,valid⟩ := history_exists (historyAt counter) (cashRoute counter) rfl
  obtain ⟨one,two,three⟩ := buyer_balance _ _ _ _ (valid 3)
  obtain ⟨x,y,w⟩ := at_counter counter _ _ z h
  have sell := one.trans x.symm
  have got := two.trans y.symm
  have pos := three.trans ((congrArg (payerClaim (historyAt counter).payment) got).trans w.symm)
  refine ⟨⟨os,?_,valid⟩,?_⟩
  · exact match os 3, (show Outcome String Nat from z .payer),sell,got,pos with
    | ⟨_,_,_⟩,⟨_,_,_⟩,rfl,rfl,rfl => rfl
  obtain ⟨_,a,b,_⟩ := counter_test z h
  intro fund
  simp only [PrincipalShares.recover,a,b]
  omega

end Obligations.Audit.BookPayer
