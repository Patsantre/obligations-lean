import Audit.BookChronologyAll
namespace Obligations.Audit.BookChronology
open Surety Security Consistency Composition SuretyConsistency
variable {Id Party : Type} [DecidableEq Id] [DecidableEq Party]
variable (p : ConsecutivePayments Id Party) (out : PostedPayments Id Party)
open Paragraphs RegistryIdentity BookReadings
variable (a b : Nat) (cut : Moment) (day amount : Nat)
local notation "s₀" => base p out a b cut day amount
local notation "L" => live p out a b cut day amount
variable (xs : Lawsuits Id Party) (r : Profile)

def claims :=
  creditorClaims out.file day (.debtorLiquidated cut) xs p.demand none p.imputation

theorem program (run : p.post = .ok out)
    (before : due p p.opening = .ok a) (after : due p (first p) = .ok b)
    (ordered : b ≤ a) (sequence : p.suretyPayment.day ≤ cut.day) (ended : cut.day ≤ day)
    (balance : out.file.collectiblePrincipal day p.demand none p.imputation = .ok amount) :
    works (refs s₀) L (histories cut day) r ∧
    ∀ files : Lawsuits Id Party,
      let answers := accepted p out a b cut day amount files r
      let actualClaims := claims p out cut day files
      let t := summaryOf out cut day files
      (∀ o, answers o ↔ ∃ n, (lo amount t ≤ n ∧ n ≤ hi amount t) ∧ o = sheet out.toPaymentSplit n) ∧
      (∀ v, actualClaims = .ok v ↔ ∃ n, v = result out.file n ∧
        ∀ o, answers o ↔ o = sheet out.toPaymentSplit n) ∧
      ((∃ err, actualClaims = .error err) ↔
        ∃ u v, answers u ∧ answers v ∧ u .surviving ≠ v .surviving) ∧
      ((∃ err, actualClaims = .error err) ↔ filingModel.gap (docket out cut day amount files) ()) := by
  refine ⟨all_lists p out a b cut day amount r run before after ordered,?_⟩
  intro files
  obtain ⟨t,seen,_,_,all,eq,gap⟩ := joint p out a b cut day files amount
    run before after ordered sequence ended balance
  have scannedOK := summary_ok out cut day files
  have et := Except.ok.inj (seen.symm.trans scannedOK.1)
  subst t
  dsimp only [claims]
  simp only [identical]
  refine ⟨all r,?_,?_,gap⟩
  · intro v
    rw [eq]
    exact single out.file amount _ scannedOK.2 _ _ r (all r) v
  · rw [eq]
    exact multiple out.file amount _ scannedOK.2 _ _ r (all r)

end Obligations.Audit.BookChronology
