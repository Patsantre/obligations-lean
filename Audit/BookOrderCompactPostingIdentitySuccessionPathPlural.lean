import Audit.BookOrderCompactPostingIdentitySuccessionPathInterval
namespace Obligations.Audit.FiniteConsistency
open BookFill BookFill.Sales BookFill.Sales.Timed BookFill.Sales.Timed.OrderAudit
open Timeline Timeline.Slices Timeline.Slices.Vouchers
open FromForm FromForm.Common FromForm.Common.Union.Calendar
open FromForm.Common.Union.Calendar.Court FromForm.Common.Union.Calendar.Court.Recovered

variable {P B J Q : Type} [DecidableEq P] [DecidableEq B]
open Surety (Moment)
open Subsidiary (Portion)
open PortionPartitionConsistency
namespace History
namespace Posting
open Refunds
namespace IdentityCheck
namespace Succession
namespace Path

variable (seen : Moment) (ch : ClaimTransfer.Character)
def plural (u : Debtors P) := ∀ p, u ≠ .sole p

def isChange : Deed P → Prop
  | .substitute .. => True
  | _ => False

theorem keepsBoth (d : Deed P) (s : Step P) (k : proven seen ch d s)
    (h : plural s.prior.debtors) (no : ¬ isChange d) :
    ∃ j, d = .jointSale j ∧ j.justified ch s ∧ s.next.debtors = s.prior.debtors ∧
      s.next.creditor ≠ j.original.move.debtor ∧ s.next.creditor ≠ j.incoming.move.debtor := by
  cases d with
  | substitute => exact False.elim (no trivial)
  | assign => obtain ⟨_,_,_,_,_,rfl⟩ := k; exact False.elim (h _ rfl)
  | assume => obtain ⟨_,_,_,_,_,_,rfl⟩ := k; exact False.elim (h _ rfl)
  | jointSale j =>
    change j.justified ch s at k
    have e := k.2.2.2
    subst s
    exact ⟨j,rfl,k,rfl,k.2.1.2.1,fun v => k.2.2.1.2.1 (k.1.2.2.2.2.1.symm.trans v)⟩

theorem persistent (c : Card P) (a b : Layout P) (ds : List (Deed P))
    (v : Valid c seen ch a ds b) (i : Nat) (h : plural (a i).current.debtors)
    (no : ∀ d ∈ ds, inside (scope d) i → ¬ isChange d) :
    (b i).current.debtors = (a i).current.debtors ∧
    ∀ d ∈ ds, inside (scope d) i → ∃ j, d = .jointSale j ∧ j.parties = (a i).current.debtors ∧
      j.aligned ∧ j.title ch j.original ∧ j.title ch j.incoming := by
  induction v with
  | done => exact ⟨rfl,by simp⟩
  | @step a b d ds s p k _ ih =>
    have skip : inside s.part i → ¬ isChange d := by
      rw [(recorded _ _ _ _ p).2]
      exact no d (.head _)
    have w : (write s a i).current.debtors = (a i).current.debtors := by
      rw [write]
      split
      · next u =>
        have e := (k.2.2.2.2 i u).1
        rw [e] at h ⊢
        obtain ⟨_,_,_,r,_⟩ := keepsBoth _ _ _ _ p h (skip u)
        exact r
      rfl
    have tail := ih (w.symm ▸ h) (fun x m => no x (.tail _ m))
    rw [w] at tail
    refine ⟨tail.1,?_⟩
    intro x m u
    rcases List.mem_cons.mp m with rfl|t
    · rw [← (recorded _ _ _ _ p).2] at u
      have e := (k.2.2.2.2 i u).1
      rw [e] at h ⊢
      obtain ⟨j,r,g,_⟩ := keepsBoth _ _ _ _ p h (skip u)
      rw [← g.2.2.2]
      exact ⟨j,r,rfl,g.1,g.2.1,g.2.2.1⟩
    exact tail.2 _ t u

theorem pluralDemands (f : File P) (reg : Register P) (z w : Snapshot P) (r t : Setoff.Result P)
    (q p : Demand P) (file : reg (address q) = some (.sequence f))
    (key : address p = address q) (e : w.input.seen = z.input.seen)
    (le : p.span.cut.before q.span.cut = false)
    (first : supports (normalize reg) z r q) (last : supports (normalize reg) w t p)
    (i : Nat) (u : within q i) (v : within p i) (h : plural q.roles.debtors)
    (no : ∀ d ∈ interval q.span.cut p.span.cut f, inside (scope d) i → ¬ isChange d) :
    p.roles.debtors = q.roles.debtors ∧
    ∀ d ∈ f.deeds, q.span.cut.before (date d) = true → p.span.cut.before (date d) = false →
      inside (scope d) i → ∃ j, d = .jointSale j ∧ j.parties = q.roles.debtors ∧ j.aligned ∧
        j.title f.character j.original ∧ j.title f.character j.incoming := by
  obtain ⟨_,_,_,_,_,_,⟨a,ha,ka⟩,_⟩ := (normalized_exact _ _ _ _ _ file).mp first
  obtain ⟨_,_,_,_,_,_,⟨b,hb,kb⟩,_⟩ := (normalized_exact reg w t p f (key.symm ▸ file)).mp last
  rw [e] at hb
  have hist := ((extendHistory _ _ _ _ le a b ha).mp hb).2
  have x : (a i).current = q.roles := Option.some.inj (ka i u)
  have y : (b i).current = p.roles := Option.some.inj (kb i v)
  have res := persistent _ _ _ _ _ _ hist i (by rw [x]; exact h) no
  rw [x,y] at res
  refine ⟨res.1,?_⟩
  intro d m lo hi
  apply res.2 d
  simp [interval,List.mem_filter,during,active,mem_sort,m,lo,hi]

end Path
end Succession
end IdentityCheck
end Posting
end History
end Obligations.Audit.FiniteConsistency
