import Audit.BookOrderCompactPostingIdentitySuccessionVerify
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
variable (reg : Register P) (z : Snapshot P) (r : Setoff.Result P) (q : Demand P)

theorem unique_roles (w : Snapshot P) (s : Setoff.Result P) (p : Demand P)
    (h : supports reg z r q) (k : supports reg w s p)
    (same : address q = address p) (cut : q.span.cut = p.span.cut)
    (seen : z.input.seen = w.input.seen) (i : Nat) (u : within q i) (v : within p i) :
    q.roles = p.roles ∧ q.span.target = p.span.target := by
  obtain ⟨m,a,f,d,_,eq,_,_,vq,_⟩ := h.1
  obtain ⟨n,b,g,e,_,ep,_,_,vp,_⟩ := k.1
  rw [same,g] at f
  cases f
  rw [← compute_exact,cut,seen,(compute_exact ..).mpr e] at d
  cases d
  have t := vq i u
  rw [vp i v] at t
  exact ⟨(Option.some.inj t).symm,eq.symm.trans ep⟩

theorem no_unit (a : State) (d : DebtId) (t : Moment) (lo n : Nat)
    (zero : amount a d t ⟨lo,lo+n⟩ = 0) : ∀ i, lo ≤ i → i < lo+n → ¬a d t i := by
  simp only [amount,Nat.add_sub_cancel_left] at zero
  induction n with
  | zero => intro i h k; omega
  | succ n ih =>
    rw [unitSum] at zero
    intro i l u h
    by_cases e : i = lo+n
    · subst i
      simp [h] at zero
    exact ih (by omega) i l (by omega) h

theorem unspent (a : State) (h : supports reg z r q) (k : accountsFor r a q.span) :
    ∀ i, within q i → ¬a (address q) q.span.cut i := by
  obtain ⟨_,_,_,_,_,_,_,_,_,e⟩ := h.1
  obtain ⟨_,n,u,v⟩ := k
  rw [live,u] at e
  have eq := Except.ok.inj e
  have zero : amount a (address q) q.span.cut (segment q.span q.span.size) = 0 := by
    change amount a (address q) q.span.cut (segment q.span q.span.size) + n = q.span.size at v
    omega
  exact fun i m => no_unit _ _ _ _ _ zero i m.1 m.2

end Succession
end IdentityCheck
end Posting
end History
end Obligations.Audit.FiniteConsistency
