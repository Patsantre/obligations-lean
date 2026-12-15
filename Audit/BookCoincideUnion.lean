import Audit.BookCoincideHeirs
import Audit.BookUnionTests
namespace Obligations.Audit.BookCoincide
set_option maxRecDepth 8192
set_option maxHeartbeats 2000000
set_option synthInstance.maxSize 512
open BookParties ClaimTransfer ClaimTransfer.Statutory
open Surety (Moment)
variable {K P I A : Type}

open Confusion
variable [DecidableEq P]

def clean (out : UnionResult P) := ∀ x ∈ out.shares, x.debtor ≠ x.creditor

theorem registration (u : Confusion.Union P) (price : Principal P) (seen : Moment)
    (earlier : List PriorEvent) (out : UnionResult P)
    (orig : price.price.target.creditor ≠ price.price.target.debtor)
    (outside : ∀ state, price.chain.atTime u.registration.effective = .ok state →
      state.account.holder ≠ price.price.target.debtor)
    (h : u.atRegistration price seen .ordinary earlier = .ok out) :
    clean out := by
  have moved (state) (hit : (price.chain.atTime u.registration.effective).mapError Confusion.Issue.title = .ok state) :
      state.account.holder ≠ price.price.target.debtor := by
    apply outside
    cases e : price.chain.atTime u.registration.effective <;> rw [e] at hit <;> cases hit
    rfl
  simp only [Confusion.Union.atRegistration,bind,Except.bind,pure,Except.pure,throw,MonadExceptOf.throw] at h
  repeat' first | split at h | contradiction
  all_goals cases h
  all_goals rename_i result
  all_goals apply traverse clean _ _ _ _ (by simp [clean]) result
  all_goals
    rintro ⟨person,part⟩ mem y good z run
    have diff : person ≠ price.price.target.debtor := by
      split at mem <;> simp only [List.mem_cons,List.not_mem_nil,or_false,Prod.mk.injEq] at mem
      · exact mem.1.symm ▸ orig
      rcases mem with ⟨e,_⟩|⟨e,_⟩
      · rw [e]; apply moved; assumption
      exact e.symm ▸ orig
    repeat' first | split at run | contradiction
    all_goals cases run
    all_goals try exact good
    all_goals
      intro x mx
      obtain h | e := (BookPair.last_mem ..).mp mx
      · subst x
        first | exact Ne.symm diff | (rename_i test; simp only [Bool.and_eq_true,bne_iff_ne,beq_iff_eq,diff,true_and] at test; intro eq; apply test; exact ⟨⟨by assumption,diff⟩,eq.symm⟩)
      exact good x e

end Obligations.Audit.BookCoincide
