import Audit.BookOrderCompactPostingIdentitySuccessionAllocate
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
variable (qs : List (Demand P)) (d : DebtId) (t : Moment)

variable (reg : Register P) (z : Snapshot P)
theorem named (ok : validBook reg z qs) (m : Material P) (h : reg d = some m)
    (v : Frame P) (run : compute t z.input.seen m = .ok v)
    (i : Nat) (w : claimed qs d t i = true) : ∃ r, v.parties i = some r := by
  obtain ⟨q,k,rfl,rfl,u⟩ := (claimed_exact ..).mp w
  obtain ⟨_,_,a⟩ := ok
  obtain ⟨_,_,f,e,_,_,_,_,b,_⟩ := (a q k).1
  rw [h] at f
  cases f
  rw [← compute_exact,run] at e
  cases e
  exact ⟨_,b i u⟩

theorem limits (ok : validBook reg z qs) (c : ClaimTransfer.Principal P)
    (h : reg d = some (.creditor c)) (state : Chain c) (g : Option ClaimTransfer.GrantedPart)
    (duty : Discharge.Duty String P) (date : z.input.seen.before t = false)
    (e : c.chain.atTime t = .ok state) (u : c.snapshot t = .ok (g,duty))
    (k : fits (shares c g state)) (n : Nat) :
    let s := shares c g state
    volume qs d t n = inBlock qs d t (acquired s) n + inBlock qs d t (kept s) n ∧
    inBlock qs d t (acquired s) n ≤ s.held ∧ inBlock qs d t (kept s) n ≤ s.retained ∧
    volume qs d t n + state.account.discharged ≤ s.source.face := by
  let s := shares c g state
  have partition := allocation qs d t (acquired s) (kept s) n (by
    intro i w
    have run : compute t z.input.seen (.creditor c) = .ok (byAssignment s) :=
      (compute_exact ..).mpr ⟨date,state,g,duty,e,u,k,rfl⟩
    obtain ⟨r,v⟩ := named _ _ _ _ _ ok _ h _ run _ w
    have either := (entitled s k i r).mp v
    have ex := exclusive s k i
    rw [Bool.eq_false_iff]
    simp only [Ne,Portion.has,Bool.and_eq_true,decide_eq_true_eq]
    exact ⟨fun a b => ex ⟨a,b⟩,fun a => either.elim And.left (fun b => False.elim (a b.1))⟩)
  have l := block_limit qs d t (acquired s) n
  have r := block_limit qs d t (kept s) n
  rw [(lengths s k).1] at l
  rw [(lengths s k).2.1] at r
  refine ⟨partition,l,r,?_⟩
  have balance : s.held + s.retained + state.account.discharged = s.source.face := by
    have a := state.account.balanced
    have b := state.account.withinRemaining
    simp only [s,shares,ClaimTransfer.Account.holderBalance]
    omega
  change _ ≤ s.source.face
  omega

end Succession
end IdentityCheck
end Posting
end History
end Obligations.Audit.FiniteConsistency
