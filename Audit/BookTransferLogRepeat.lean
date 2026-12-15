import Audit.BookTransferLogJoint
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

def same (xs ys : List Row) :=
  ∀ a, visible a = true → (a ∈ xs ↔ a ∈ ys)

theorem stable (xs ys : List Row) (h : same xs ys) :
    state xs = state ys := by
  funext t
  have eq (k : Credit → Nat) : total (weight t k) xs = total (weight t k) ys := by
    apply invariant
    intro r m
    by_cases hr : visible r = true
    · exact h r hr
    exact False.elim (m (if_neg (fun g => hr g.1)))
  simp only [state,eq]

theorem reliable (xs ys : List Row) (h : same xs ys) (ok : admitted xs) :
    admitted ys := by
  intro a m vis
  obtain ⟨good,unique⟩ := ok _ ((h _ vis).mpr m) vis
  exact ⟨good,fun b n seen => unique b ((h _ seen).mpr n) seen⟩

def sameReports (rs ss : Report) :=
  ∀ a, through a.1 actual.cut → (a ∈ rs ↔ a ∈ ss)

theorem agrees (xs ys : List Row) (rs ss : Report) (h : same xs ys)
    (k : sameReports rs ss) (f : Nat → Nat) :
    respects xs rs f ↔ respects ys ss f := by
  unfold respects
  rw [stable xs ys h]
  exact ⟨fun law a m t => law a ((k a t).mpr m) t,fun law a m t => law a ((k a t).mp m) t⟩

variable (mode : Reading) (date : Bool) (d : Int) (court : Nat) (q : Journal → Nat → Prop)
    (xs : List Row) (rs : Report) (x : Nat) (c : Causation) (u v : Nat)

theorem unchanged (ys : List Row) (ss : Report) (h : same xs ys) (k : sameReports rs ss) :
    joint mode date d court q xs rs x c u v ↔ joint mode date d court q ys ss x c u v := by
  have eq : admitted xs ↔ admitted ys :=
    ⟨reliable xs ys h,reliable ys xs (fun a m => (h a m).symm)⟩
  simp only [joint,sound,eq,stable xs ys h,agrees xs ys rs ss h k]

theorem replay (r : Row) (m : r ∈ xs) (qs : Queries) :
    check mode date d court (r::xs) rs x c u v qs =
      check mode date d court xs rs x c u v qs := by
  have h : same (r::xs) xs := by
    intro a _
    rw [List.mem_cons]
    exact ⟨fun z => z.elim (fun e => e.symm ▸ m) id, Or.inr⟩
  apply Bool.eq_iff_iff.mpr
  rw [check_exact,check_exact]
  exact unchanged _ _ _ _ _ _ _ _ _ _ _ _ _ h (fun _ _ => Iff.rfl)

end Obligations.Audit.BookTransferLog
