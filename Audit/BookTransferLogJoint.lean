import Audit.BookTransferLogObservations
namespace Obligations.Audit.BookTransferLog
open BookBeneficiary
open BookExpenseLink (recourse evidence)
open BookUnified (burden contribution ledger105)
open BookBankGap (actual)
open BookAuthorArchive (Journal Queries asks)
open BookCoercion (Reading)
open IndependentGuarantee.BeneficiaryLiability (Causation)
set_option maxRecDepth 8192
set_option maxHeartbeats 3600000
open Surety (Moment)
open BookRecoup (Credit)
open IndependentGuarantee.Variation (Reimbursement)
open IndependentGuarantee.BeneficiaryLiability (Restoration)
variable (mode : Reading) (date : Bool) (d : Int) (court : Nat) (q : Journal → Nat → Prop)
    (xs : List Row) (rs : Report) (x : Nat) (c : Causation) (u v : Nat)

def balances (z : Credit) (e : Nat) :=
  BookRecoup.remaining ledger105.contract.bank d.toNat 0 z.bank 0 = .ok u ∧
    BookRecoup.remaining ledger105.principal (burden d) e z.principal z.expense = .ok v

def joint :=
  admitted xs ∧ (state xs actual.cut).reimbursed = contribution ∧
  ∃ e, BookExpenseLink.extra x c = some e ∧
    BookExpenseLink.atDate mode date d court q x c d.toNat (burden d + e) ∧
    sound xs rs d e ∧ balances d u v (state xs actual.cut) e

theorem joint_iff :
    joint mode date d court q xs rs x c u v ↔
    admitted xs ∧ (state xs actual.cut).reimbursed = contribution ∧
      BookRecoup.combined mode date d court q (points xs rs) x c (timeline xs) u v := by
  unfold joint BookRecoup.combined
  apply and_congr_right
  intro _
  apply and_congr_right
  intro paid
  apply exists_congr
  intro e
  have funded : BookBridge.funded .full [] (BookUnified.dossier (points xs rs) d) contribution 0 :=
    ⟨by simp [BookRecourse.explains],Nat.le_refl 420⟩
  rw [and_iff_right funded,and_iff_right (prior xs rs paid),sound_iff,
    BookRecoup.residual,terminal]
  rfl

def check (qs : Queries) :=
  inspect xs && (decide ((state xs actual.cut).reimbursed = contribution) &&
    BookRecoup.check mode date d court (points xs rs) x c (timeline xs) u v qs)

theorem check_exact (qs : Queries) :
    check mode date d court xs rs x c u v qs = true ↔
      joint mode date d court (asks qs) xs rs x c u v := by
  rw [check,Bool.and_eq_true,inspect_iff,Bool.and_eq_true,decide_eq_true_iff,
    BookRecoup.check_exact,joint_iff]

theorem conserved (h : joint mode date d court q xs rs x c u v) :
    let z := state xs actual.cut
    ∃ e, BookExpenseLink.extra x c = some e ∧ u + z.bank = d.toNat ∧
      v + z.principal + z.expense = burden d + e ∧
      u + v + z.bank + z.principal + z.expense = 50 + e := by
  have result := BookRecoup.conserved _ _ _ _ _ _ _ _ _ _ _ ((joint_iff ..).mp h).2.2
  rw [terminal] at result
  exact result

end Obligations.Audit.BookTransferLog
