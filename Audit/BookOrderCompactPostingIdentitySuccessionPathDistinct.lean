import Audit.BookOrderCompactPostingIdentitySuccessionPathPlural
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
theorem differentSigners (a : DebtAssumption.Agreement String P)
    (facts : DebtAssumption.Facts String P) (t : Moment) (d : DebtAssumption.Decision)
    (h : a.decide facts t seen = .ok d) :
    a.ref.original ≠ a.ref.creditor ∧ a.ref.original ≠ a.ref.incoming ∧ a.ref.creditor ≠ a.ref.incoming := by
  by_cases bad : (a.ref.original == a.ref.creditor || a.ref.original == a.ref.incoming ||
    a.ref.creditor == a.ref.incoming) = true
  · conv at h => lhs; whnf
    generalize seen.before t = b at h
    cases b <;> cases t2 : facts.completeThrough.before seen <;>
      simp [pure,Except.pure,t2,bad,bind,Except.bind,throw,throwThe,MonadExceptOf.throw] at h <;> cases h
  simpa [not_or,and_assoc] using bad

def distinctRoles (r : Roles P) :=
  match r.debtors with
  | .sole a => a ≠ r.creditor
  | .solidary a b | .subsidiary a b => a ≠ r.creditor ∧ a ≠ b ∧ r.creditor ≠ b

theorem afterStep (d : Deed P) (s : Step P) (p : proven seen ch d s) : distinctRoles s.next := by
  cases d with
  | assign => obtain ⟨_,n,_,_,_,rfl⟩ := p; exact Ne.symm n
  | assume a facts t x =>
    obtain ⟨dec,h,_,signed,_,_,rfl⟩ := p
    have ne := differentSigners seen a facts t dec h
    cases m : dec.mode <;> simp only [replace,m,distinctRoles]
    · exact ne.1
    · exact Ne.symm ne.2.2
    · exact ne
    exact ne
  | substitute j a facts t x =>
    obtain ⟨k,dec,h,_,_,_,_,_,rfl⟩ := p
    have ne := differentSigners seen a facts t dec h
    cases m : j.mode <;> cases u : j.seat <;>
      simp only [Change.step,Change.pair,m,u,distinctRoles]
    all_goals first
      | exact ⟨Ne.symm ne.2.2,Ne.symm k.2.1,Ne.symm k.2.2⟩
      | exact ⟨k.2.2,k.2.1,ne.2.2⟩
  | jointSale j =>
    obtain ⟨k,u,v,rfl⟩ := p
    have n := k.2.2.2.2.2.2
    have ne : j.original.move.toParty ≠ j.incoming.move.debtor :=
      fun h => v.2.1 (k.2.2.2.2.1.symm.trans h)
    cases e : j.mode <;> simp only [JointSale.step,JointSale.parties,e,distinctRoles] <;>
      exact ⟨Ne.symm u.2.1,n,ne⟩

theorem staysSeparate (c : Card P) (a b : Layout P) (ds : List (Deed P))
    (v : Valid c seen ch a ds b) (i : Nat) (h : distinctRoles (a i).current) : distinctRoles (b i).current := by
  induction v with
  | done => exact h
  | step p _ _ ih =>
    apply ih
    rw [write]
    split
    · exact afterStep _ _ _ _ p
    exact h

theorem separateDemand (f : File P) (reg : Register P) (z : Snapshot P) (r : Setoff.Result P)
    (q : Demand P) (file : reg (address q) = some (.sequence f))
    (start : f.source.target.debtor ≠ f.source.target.creditor)
    (ok : supports (normalize reg) z r q) : distinctRoles q.roles := by
  obtain ⟨_,_,_,n,_,_,⟨a,⟨_,ds,_,v⟩,k⟩,_⟩ := (normalized_exact _ _ _ _ _ file).mp ok
  have x : (a q.span.lo).current = q.roles :=
    Option.some.inj (k _ ⟨Nat.le_refl _,by omega⟩)
  rw [← x]
  exact staysSeparate _ _ _ _ _ _ v _ start

end Path
end Succession
end IdentityCheck
end Posting
end History
end Obligations.Audit.FiniteConsistency
