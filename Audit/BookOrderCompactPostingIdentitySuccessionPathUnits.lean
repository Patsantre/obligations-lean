import Audit.BookOrderCompactPostingIdentitySuccessionPathOrder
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

variable (c : Card P) (seen : Moment) (ch : ClaimTransfer.Character)
def applies (s : Step P) (i : Nat) (x : Slot P) :=
  s.key = code c.target ∧ s.part.lo < s.part.hi ∧ s.part.hi ≤ c.face ∧
  s.effective.before s.start = false ∧
  (inside s.part i → x.current = s.prior ∧ x.last.all (fun t => t.before s.start) = true)

def advance (s : Step P) (i : Nat) (x : Slot P) : Slot P :=
  if inside s.part i then ⟨s.next,some s.effective⟩ else x

def trajectory (i : Nat) (x : Slot P) : List (Deed P) → Slot P → Prop
  | [], y => x = y
  | d :: ds, y => ∃ s, proven seen ch d s ∧ applies c s i x ∧
      trajectory i (advance s i x) ds y

theorem pointwise (a b : Layout P) (ds : List (Deed P)) :
    Valid c seen ch a ds b ↔ ∀ i, trajectory c seen ch i (a i) ds (b i) := by
  constructor
  · intro h
    induction h with
    | done => exact fun _ => rfl
    | step p k _ ih =>
      obtain ⟨u,v,w,e,m⟩ := k
      intro i
      rw [trajectory]
      exact ⟨_,p,⟨u,v,w,e,m i⟩,ih i⟩
  induction ds generalizing a with
  | nil =>
    intro h
    have eq : a = b := funext (fun i => h i)
    subst b
    exact .done _
  | cons d ds ih =>
    intro h
    have first := h 0
    rw [trajectory] at first
    obtain ⟨s,p,⟨u,v,w,e,_⟩,_⟩ := first
    have step (i : Nat) : applies c s i (a i) ∧ trajectory c seen ch i (write s a i) ds (b i) := by
      have k := h i
      rw [trajectory] at k
      obtain ⟨t,j,l,n⟩ := k
      have eq := Except.ok.inj (((read_exact ..).mpr j).symm.trans ((read_exact ..).mpr p))
      subst t
      exact ⟨l,n⟩
    exact .step p ⟨u,v,w,e,fun i => (step i).1.2.2.2.2⟩
      (ih _ (fun i => (step i).2))

end Path
end Succession
end IdentityCheck
end Posting
end History
end Obligations.Audit.FiniteConsistency
