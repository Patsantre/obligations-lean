import Audit.BookOrderCompactPostingSpan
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

def probesOf : List (Span P) → List (Probe P)
  | [] => []
  | s :: ss => cells s s.size ++ probesOf ss

def balances (r : Setoff.Result P) : List (Span P) → Except (Damages.Issue String) Bool
  | [] => .ok true
  | s :: ss => do
    let x ← balanced s r
    let y ← balances r ss
    return x && y

def accountsFor (r : Setoff.Result P) (a : State) (s : Span P) :=
  (∀ q ∈ cells s s.size, reflects r a q) ∧ ∃ k,
    r.remaining s.target s.cut (.part (segment s s.size)) = .ok k ∧
    amount a (s.target.contract,s.target.duty) s.cut (segment s s.size) + k = s.size

theorem balances_exact (r : Setoff.Result P) (a : State) (ss : List (Span P)) :
    ((∀ q ∈ probesOf ss, reflects r a q) ∧ balances r ss = .ok true) ↔
      ∀ s ∈ ss, accountsFor r a s := by
  induction ss with
  | nil => simp [probesOf,balances]
  | cons s ss ih =>
    have split : (∀ q ∈ probesOf (s::ss), reflects r a q) ↔
        (∀ q ∈ cells s s.size, reflects r a q) ∧ (∀ q ∈ probesOf ss, reflects r a q) := by
      rw [probesOf]
      constructor
      · intro h
        exact ⟨fun q e => h q (List.mem_append_of_mem_left _ e),
          fun q e => h q (List.mem_append_of_mem_right _ e)⟩
      rintro ⟨u,v⟩ q e
      exact (splitMem _ _ e).elim (u q) (v q)
    have step : balances r (s::ss) = .ok true ↔
        balanced s r = .ok true ∧ balances r ss = .ok true := by
      cases h : balanced s r <;> cases k : balances r ss <;>
        simp [balances,h,k,bind,Except.bind,pure,Except.pure]
    rw [split,step,List.forall_mem_cons,← ih]
    constructor
    · rintro ⟨⟨u,v⟩,x,y⟩
      exact ⟨⟨u,(balanced_exact s r a u).mp x⟩,v,y⟩
    rintro ⟨⟨u,x⟩,v,y⟩
    exact ⟨⟨u,v⟩,(balanced_exact s r a u).mpr x,y⟩

end Posting
end History
end Obligations.Audit.FiniteConsistency
