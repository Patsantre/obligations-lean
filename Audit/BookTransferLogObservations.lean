import Audit.BookTransferLogEvery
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

abbrev Report := List (Moment × Nat)
def points (xs : List Row) (rs : Report) :=
  (rs.filter fun a => decide (through a.1 actual.cut)).map
    fun a => Point.mk (state xs a.1).reimbursed a.2

theorem prior (xs : List Row) (rs : Report)
    (matched : (state xs actual.cut).reimbursed = contribution) :
    ∀ a ∈ points xs rs, a.reimbursed ≤ contribution := by
  intro a m
  obtain ⟨⟨t,v⟩,mem,rfl⟩ := List.mem_map.mp m
  have le : through t actual.cut := of_decide_eq_true (List.mem_filter.mp mem).2
  exact Nat.le_trans (increasing xs t actual.cut le).1 (Nat.le_of_eq matched)

def respects (xs : List Row) (rs : Report) (f : Nat → Nat) :=
  ∀ a ∈ rs, through a.1 actual.cut → f (state xs a.1).reimbursed = a.2

theorem curve_iff (xs : List Row) (rs : Report) (f : Nat → Nat) :
    consistent 450 50 (points xs rs) f ↔ consistent 450 50 [] f ∧ respects xs rs f := by
  constructor
  · rintro ⟨a,rows,h⟩
    refine ⟨⟨a,?_,h⟩,?_⟩
    · intro p m
      apply rows
      simp [anchors] at m ⊢
      exact m.imp_right Or.inl
    intro u m le
    exact rows ⟨_,u.2⟩ (.tail _ (.tail _ (List.mem_map_of_mem
      (fun a : Moment × Nat => Point.mk (state xs a.1).reimbursed a.2)
      (List.mem_filter.mpr ⟨m,decide_eq_true le⟩))))
  rintro ⟨⟨a,rows,h⟩,seen⟩
  refine ⟨a,?_,h⟩
  intro p m
  rcases List.mem_cons.mp m with rfl|m
  · exact rows _ (.head _)
  rcases List.mem_cons.mp m with rfl|m
  · exact rows _ (.tail _ (.head _))
  obtain ⟨u,hit,rfl⟩ := List.mem_map.mp m
  exact seen u (List.mem_filter.mp hit).1 (of_decide_eq_true (List.mem_filter.mp hit).2)

def sound (xs : List Row) (rs : Report) (d : Int) (e : Nat) :=
  (state xs actual.cut).bank ≤ d.toNat ∧
    ∃ f, consistent 450 50 [] f ∧ respects xs rs f ∧ f 420 = burden d ∧
      ∀ t, through t actual.cut → BookRecoup.covers f e (state xs t)

theorem sound_iff (xs : List Row) (rs : Report) (d : Int) (e : Nat) :
    BookRecoup.viable (points xs rs) d (timeline xs) e ↔ sound xs rs d e := by
  rw [BookRecoup.viable,terminal,and_iff_right (chronology xs)]
  apply and_congr_right
  intro _
  apply exists_congr
  intro f
  rw [curve_iff,and_assoc]
  apply and_congr_right
  intro h
  have first : f 0 = 0 := h.2.1 ⟨0,0⟩ (.head _)
  rw [coverage xs f e first]

end Obligations.Audit.BookTransferLog
