import Audit.BookOrderCompactPostingIdentitySuccessionWitness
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
instance (q : Demand P) (i : Nat) : Decidable (within q i) := by unfold within; infer_instance

def claimed (i : Nat) :=
  qs.any fun q => decide (address q = d ∧ q.span.cut = t ∧ within q i)

theorem claimed_exact (i : Nat) : claimed qs d t i = true ↔
    ∃ q ∈ qs, address q = d ∧ q.span.cut = t ∧ within q i := by
  simp [claimed]

def volume (n : Nat) := unitSum (fun i => if claimed qs d t i then 1 else 0) 0 n

theorem once (n : Nat) :
    volume (qs ++ qs) d t n = volume qs d t n := by
  have eq : claimed (qs ++ qs) d t = claimed qs d t := by
    funext i
    apply Bool.eq_iff_iff.mpr
    rw [claimed_exact,claimed_exact]
    constructor
    · rintro ⟨q,m,w⟩
      exact ⟨q,(splitMem _ _ m).elim id id,w⟩
    rintro ⟨q,m,w⟩
    exact ⟨q,List.mem_append_of_mem_left _ m,w⟩
  rw [volume,eq,volume]

theorem excluded (a : State) (h : outstandingAll a qs) (i : Nat)
    (m : claimed qs d t i = true) : ¬ a d t i := by
  obtain ⟨q,u,rfl,rfl,w⟩ := (claimed_exact ..).mp m
  exact h q u _ w

theorem ceiling (a : State) (h : outstandingAll a qs) (n : Nat) :
    volume qs d t n + amount a d t ⟨0,n⟩ ≤ n := by
  simp only [volume,amount,Nat.sub_zero]
  induction n with
  | zero => simp [unitSum]
  | succ n ih =>
    rw [unitSum,unitSum,Nat.zero_add]
    cases e : claimed qs d t n with
    | true => simp only [excluded qs d t a h n e,if_true,if_false]; omega
    | false => simp only [Bool.false_eq_true,if_false]; split <;> omega

end Succession
end IdentityCheck
end Posting
end History
end Obligations.Audit.FiniteConsistency
