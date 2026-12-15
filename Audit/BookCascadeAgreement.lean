import Audit.BookCascadeCheck
namespace Obligations.Audit.BookCascade
open BookRefund BookImpute
open BookApportion (Amounts distinct uniqueNames)
open Surety (Moment)
open ClaimTransfer.Statutory (Evidence)
set_option maxRecDepth 8192
set_option maxHeartbeats 2000000

variable (cut seen : Moment) (os : Sources) (cs : List Case) (ss : List Step)
  (facts : String → Facts)

theorem posted (ok : agreed cut seen os cs ss facts) :
    ∃ out, result ss (opening cs) = .ok out ∧ ∀ c ∈ cs, out c.t.id = c.remaining := by
  exact ⟨_,computed _ _ (ready _ _ _ _ ok.2.1) _ ok.2.2,observed _ _ _ _ _ ok.1 ok.2.2⟩

theorem agreement (ds : List Case) (eq : opening cs = opening ds)
    (a : agreed cut seen os cs ss facts) (b : agreed cut seen os ds ss facts) :
    (∀ s ∈ ss, distributed cut cs s = distributed cut ds s) ∧
    ∀ c ∈ cs, ∀ d ∈ ds, c.t.id = d.t.id → c.remaining = d.remaining := by
  have follows' := b.2.2
  rw [← eq] at follows'
  refine ⟨unique _ _ (ready _ _ _ _ a.2.1) _ _ a.2.2 follows',?_⟩
  obtain ⟨x,left,l⟩ := posted _ _ _ _ _ _ a
  obtain ⟨y,right,r⟩ := posted _ _ _ _ _ _ b
  rw [eq] at left
  cases Except.ok.inj (left.symm.trans right)
  intro c m d n same
  rw [← l c m,← r d n,same]

theorem order_witness (rank : String → Key) (gs : Groups)
    (h : respects rank gs = true) :
    ∀ pre g post, gs = pre ++ g :: post →
      ∀ i ∈ g, (∀ j ∈ g, rank i = rank j) ∧
      ∀ j ∈ keys post, BookImpute.choose (basePair (rank i) (rank j)) =
        .ok (.firstThen .first) := by
  intro pre
  induction pre generalizing gs with
  | nil =>
    intro g post eq i m
    subst gs
    simp only [List.nil_append,respects,Bool.and_eq_true,List.all_eq_true,decide_eq_true_eq] at h
    obtain ⟨a,b⟩ := h.1.2 i m
    refine ⟨a,fun j mem => ?_⟩
    rw [ranked_pair,rule,if_pos (b _ mem)]
  | cons p pre ih =>
    intro g post eq
    subst gs
    change respects rank (p :: (pre ++ g :: post)) = true at h
    rw [respects,Bool.and_eq_true] at h
    exact ih _ h.2 g post rfl

end Obligations.Audit.BookCascade
