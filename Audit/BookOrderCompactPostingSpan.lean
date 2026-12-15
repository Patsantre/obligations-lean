import Audit.BookOrderCompactPostingReplay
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

structure Span (P : Type) where
  target : Discharge.Target String P
  cut : Moment
  lo : Nat
  size : Nat

variable (s : Span P)
def atIndex (i : Nat) : Probe P := ⟨s.target,s.cut,s.lo+i⟩
def cells : Nat → List (Probe P)
  | 0 => []
  | n+1 => atIndex s n :: cells n

variable (r : Setoff.Result P)
def sumOpen : Nat → Except (Damages.Issue String) Nat
  | 0 => .ok 0
  | n+1 => do
    let x ← outstanding r (atIndex s n)
    let y ← sumOpen n
    return y+x

def segment (n : Nat) : Portion := ⟨s.lo,s.lo+n⟩

theorem sum_exact (a : State) (n : Nat)
    (ok : ∀ q ∈ cells s n, reflects r a q) :
    ∃ k, sumOpen s r n = .ok k ∧
      amount a (s.target.contract,s.target.duty) s.cut (segment s n) + k = n := by
  induction n with
  | zero => exact ⟨0,rfl,by simp [amount,segment,unitSum]⟩
  | succ n ih =>
    rw [cells,List.forall_mem_cons] at ok
    obtain ⟨x,hx,ax⟩ := ok.1
    obtain ⟨y,hy,ay⟩ := ih ok.2
    refine ⟨y+x,by rw [sumOpen,hx]; simp [bind,Except.bind,hy]; rfl,?_⟩
    simp only [amount,atIndex,cell,segment,Nat.add_sub_cancel_left,unitSum] at ax ay ⊢
    simp only [Nat.add_zero,Nat.zero_add] at ax
    omega

def balanced : Except (Damages.Issue String) Bool := do
  let k ← sumOpen s r s.size
  let m ← r.remaining s.target s.cut (.part (segment s s.size))
  return decide (k = m)

theorem balanced_exact (a : State) (ok : ∀ q ∈ cells s s.size, reflects r a q) :
    balanced s r = .ok true ↔ ∃ k,
      r.remaining s.target s.cut (.part (segment s s.size)) = .ok k ∧
      amount a (s.target.contract,s.target.duty) s.cut (segment s s.size) + k = s.size := by
  obtain ⟨v,hv,eq⟩ := sum_exact s r a _ ok
  cases h : r.remaining s.target s.cut (.part (segment s s.size)) with
  | error e => simp [balanced,hv,h,bind,Except.bind]
  | ok m =>
    simp [balanced,hv,h,bind,Except.bind,pure,Except.pure]
    omega

end Posting
end History
end Obligations.Audit.FiniteConsistency
