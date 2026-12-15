import Audit.BookReconcileLogUnique
namespace Obligations.Audit.BookReconcileLog
open BookTransferLog
open BookBankGap (actual)
open BookRecoup (Credit)
open Surety (Moment)
open IndependentGuarantee.Variation (byTime)
open IndependentGuarantee.BeneficiaryLiability
set_option maxRecDepth 8192
set_option maxHeartbeats 2400000

theorem rev (a : Refund) (ys : List Refund) : a ∈ ys.reverse ↔ a ∈ ys := by
  induction ys with
  | nil => simp
  | cons b ys ih => simp [List.reverse_cons,ChoiceLossBook.mem_append,ih,or_comm]

theorem complete (ys seen out : List Refund) (h : collect ys seen = .ok out)
    (ok : agrees seen) :
    agrees out ∧ ∀ a, a ∈ out ↔ a ∈ seen ∨ a ∈ ys := by
  induction ys generalizing seen with
  | nil =>
    have e : seen.reverse = out := Except.ok.inj h
    subst out
    simp [agrees,rev] at ok ⊢
    exact ok
  | cons a ys ih =>
    rw [step] at h
    have info := lookup seen a.1
    cases found : seen.lookup a.1 <;> rw [found] at info h
    · have none : ∀ v, (a.1,v) ∉ seen := info
      have fresh : agrees (a::seen) := by
        intro b mb c mc eq
        rcases List.mem_cons.mp mb with rfl|bin <;> rcases List.mem_cons.mp mc with rfl|cin
        · rfl
        · exact False.elim (none c.2 (by rw [eq]; exact cin))
        · exact False.elim (none b.2 (by rw [←eq]; exact bin))
        exact ok b bin c cin eq
      obtain ⟨u,m⟩ := ih _ h fresh
      exact ⟨u,fun b => by simp only [m,List.mem_cons,or_assoc,or_left_comm]⟩
    · rename_i v
      have old : (a.1,v) ∈ seen := info
      by_cases eq : v = a.2
      · subst v
        obtain ⟨u,m⟩ := ih seen (by simpa using h) ok
        refine ⟨u,fun b => ?_⟩
        rw [m,List.mem_cons]
        by_cases e : b = a
        · subst b; exact iff_of_true (.inl old) (.inl old)
        simp [e]
      simp [eq] at h

theorem valid_iff (ys : List Refund) (t : Moment) :
    (∃ out, restorationRows ys t = .ok out) ↔ agrees (filtered ys t) := by
  rw [rows]
  constructor
  · rintro ⟨out,eq⟩
    obtain ⟨u,m⟩ := complete _ _ _ eq (by simp [agrees])
    exact fun a ma b mb e => u _ ((m a).mpr (.inr ma)) _ ((m b).mpr (.inr mb)) e
  intro h
  obtain ⟨out,eq,_⟩ := normalize _ h
  exact ⟨_,eq⟩

end Obligations.Audit.BookReconcileLog
