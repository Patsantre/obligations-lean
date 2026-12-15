import Audit.BookRecoupPayments
namespace Obligations.Audit.BookRecoup
open BookBeneficiary
open BookExpenseLink (recourse evidence)
open BookUnified (burden contribution ledger105)
open BookBankGap (actual)
open BookAuthorArchive (Journal Queries asks)
open BookCoercion (Reading)
open IndependentGuarantee.BeneficiaryLiability (Causation)
set_option maxRecDepth 8192
set_option maxHeartbeats 3600000

theorem run_iff (xs : List Point) (d : Int) (cs : List Credit) (e : Nat)
    (early : ∀ p ∈ xs, p.reimbursed ≤ 420) :
    test xs d cs e = true ↔ viable xs d cs e := by
  simp only [test,Bool.and_eq_true,List.all_eq_true,decide_eq_true_eq,bands_iff,viable,and_assoc]
  apply and_congr_right
  intro _
  apply and_congr_right
  intro _
  constructor
  · rintro ⟨lim,f,allowedF,_,fit⟩
    obtain ⟨⟨ext,atEnd⟩,paid⟩ := (exact_rows ..).mp fit
    refine ⟨f,⟨allowedF,ext,admissible _ _ _ _ allowedF ext⟩,atEnd,?_⟩
    intro a mem
    have := lim a mem
    have := paid a mem
    unfold covers
    omega
  rintro ⟨f,⟨allowedF,ext,_⟩,atEnd,paid⟩
  have cap (n) (hn : n ≤ 450) : f n ≤ 50 := by
    have g := allowedF n 450
    have endRow : f 450 = 50 := ext _ (.tail _ (.head _))
    omega
  refine ⟨?_,fun n => min 50 (f n),?_,fun n => Nat.min_le_left _ _,(exact_rows ..).mpr ?_⟩
  · intro a m
    have h := paid a m
    unfold covers at h
    omega
  · intro n m
    have := allowedF n m
    change min 50 (f n) ≤ min 50 (f m) + _
    omega
  refine ⟨⟨?_,(Nat.min_eq_right (cap 420 (by decide))).trans atEnd⟩,?_⟩
  · intro p m
    have hn : p.reimbursed ≤ 450 := by
      rcases List.mem_cons.mp m with rfl|tail
      · decide
      rcases List.mem_cons.mp tail with rfl|mem
      · decide
      exact Nat.le_trans (early p mem) (by decide)
    exact (Nat.min_eq_right (cap _ hn)).trans (ext p m)
  intro a m
  have h := paid a m
  unfold covers at h
  omega

theorem final_limits (xs : List Point) (d : Int) (cs : List Credit) (e : Nat)
    (h : viable xs d cs e) :
    (last start cs).bank ≤ d.toNat ∧ (last start cs).principal ≤ burden d ∧
      (last start cs).expense ≤ e := by
  obtain ⟨_,bankLimit,f,⟨ok,_,_⟩,eq,good⟩ := h
  have mem (l : List Credit) (a : Credit) : last a l ∈ a::l := by
    induction l generalizing a with
    | nil => exact .head _
    | cons b l ih => exact .tail _ (ih b)
  have final := mem cs start
  rcases List.mem_cons.mp final with first|m
  · rw [first]; exact ⟨Nat.zero_le _,Nat.zero_le _,Nat.zero_le _⟩
  have := good _ m
  unfold covers at this
  have below := ok (last start cs).reimbursed 420
  exact ⟨bankLimit,by omega⟩

end Obligations.Audit.BookRecoup
