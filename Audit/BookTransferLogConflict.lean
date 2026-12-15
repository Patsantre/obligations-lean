import Audit.BookTransferLogLimits
import Audit.BookBeneficiaryTests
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

def observations (xs : List Row) (rs : Report) (d : Int) :=
  anchors 450 50 (⟨420,burden d⟩ :: points xs rs)

def extendible (xs : List Row) (rs : Report) (d : Int) :=
  ∃ f, consistent 450 50 [] f ∧ respects xs rs f ∧ f 420 = burden d

theorem extension (xs : List Row) (rs : Report) (d : Int) :
    extendible xs rs d ↔ compatible (observations xs rs d) := by
  rw [← BookBeneficiary.curve_iff]
  constructor
  · rintro ⟨f,h,r,b⟩
    have old := ((curve_iff xs rs f).mpr ⟨h,r⟩).2.1
    refine ⟨f,h.1,?_⟩
    intro a m
    simp only [observations,anchors,List.mem_cons] at m
    rcases m with rfl|rfl|rfl|m
    · exact old _ (.head _)
    · exact old _ (.tail _ (.head _))
    · exact b
    · exact old _ (.tail _ (.tail _ m))
  rintro ⟨f,h,r⟩
  have old : extendsRows f (anchors 450 50 (points xs rs)) := by
    intro a m
    apply r
    simp [observations,anchors] at m ⊢
    exact m.imp_right (fun g => g.imp_right Or.inr)
  have k := (curve_iff xs rs f).mp ⟨h,old,admissible 450 50 _ _ h old⟩
  exact ⟨f,k.1,k.2,r _ (.tail _ (.tail _ (.head _)))⟩

theorem obstruction (xs : List Row) (rs : Report) (d : Int) :
    ¬ extendible xs rs d ↔
      ∃ a ∈ observations xs rs d, ∃ b ∈ observations xs rs d,
        b.attributable + (a.reimbursed - b.reimbursed) < a.attributable := by
  rw [extension]
  simp only [compatible,fits,Classical.not_forall,Nat.not_le,exists_prop]

theorem rejected (xs : List Row) (rs : Report) (d : Int)
    (t : Moment) (n : Nat) (m : (t,n) ∈ rs) (le : through t actual.cut)
    (bad : n + (420 - (state xs t).reimbursed) < burden d) :
    ¬ extendible xs rs d := by
  rintro ⟨f,h,r,b⟩
  have atTime : f (state xs t).reimbursed = n := r (t,n) m le
  have k := h.1 420 (state xs t).reimbursed
  rw [atTime,b] at k
  exact Nat.not_le_of_lt bad k

theorem diagnosis (xs : List Row) (rs : Report) (d : Int) :
    BookBeneficiary.check (observations xs rs d) = true ↔ extendible xs rs d := by
  rw [BookBeneficiary.check_iff,extension]

theorem excludes (mode : Reading) (date : Bool) (d : Int) (court : Nat) (qs : Queries)
    (xs : List Row) (rs : Report) (x : Nat) (c : Causation) (u v : Nat)
    (no : ¬ extendible xs rs d) :
    check mode date d court xs rs x c u v qs ≠ true := by
  rw [Ne,check_exact]
  rintro ⟨_,_,_,_,_,⟨_,f,h,r,b,_⟩,_⟩
  exact no ⟨f,h,r,b⟩

end Obligations.Audit.BookTransferLog
