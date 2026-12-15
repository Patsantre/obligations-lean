import Audit.BookOrderCompactPostingIdentitySuccessionPathRevisionArchiveGapBundleMissingCrossPaymentRange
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
namespace Revision
namespace Archive
namespace Gap
namespace Bundle
namespace Missing
namespace Cross

namespace Family
open RecordBook
variable (files : J → Dossier P B)
  {R : Type} (watch : Q → FiniteConsistency.Entry J) (eqs : R → Equation J)
variable [DecidableEq J] (js : List J) (qs : List Q) (es : List R)

variable {I : Type} (cs : I → Packet P) (ids : List I) (start : I)
variable [DecidableEq (Source files)]

variable {K : Type} (key : I × Bool → K)

variable (f : Source files → String) (vs : J → List (Voucher P))
local notation "lower" => forced files watch js cs key f vs
local notation "upper" => permitted files watch js cs key f vs
local notation "valid" => explainsGroup files watch js cs key f vs

def mix (a b : K → State) (pick : Nat → Prop) : K → State :=
  fun k d t n => (pick n ∧ a k d t n) ∨ (¬pick n ∧ b k d t n)

theorem mixValid (a b : K → State) (u : valid a) (v : valid b) (pick : Nat → Prop) :
    valid (mix a b pick) := by
  intro l
  have x := u l
  have y := v l
  have both (d t i) (p : Prop) (h : a (key l) d t i ↔ p) (g : b (key l) d t i ↔ p) :
      mix a b pick (key l) d t i ↔ p := by
    by_cases e : pick i <;> simp [mix,e,h,g]
  refine ⟨⟨⟨?_,?_,?_⟩,?_⟩,?_⟩
  · intro d n s t c m
    rcases m with ⟨p,h⟩|⟨p,h⟩
    · exact .inl ⟨p,x.1.1.1 d n s t c h⟩
    exact .inr ⟨p,y.1.1.1 d n s t c h⟩
  · intro r m i h
    obtain ⟨p,q⟩ := x.1.1.2.1 r m i h
    obtain ⟨g,j⟩ := y.1.1.2.1 r m i h
    by_cases e : pick i <;> simp [mix,e,p,q,g,j]
  · apply (History.faithful_iff ..).mpr
    intro q i m
    exact both _ _ _ _ ((History.faithful_iff ..).mp x.1.1.2.2 q i m)
      ((History.faithful_iff ..).mp y.1.1.2.2 q i m)
  · intro s i p q
    exact both _ _ _ _ (x.1.2 s i p q) (y.1.2 s i p q)
  intro s m i p q
  exact both _ _ _ _ (x.2 s m i p q) (y.2 s m i p q)

open scoped Classical
theorem bitMono (p q : Nat → Prop) (h : ∀ i, p i → q i) (lo len : Nat) :
    unitSum (fun i => if p i then 1 else 0) lo len ≤
    unitSum (fun i => if q i then 1 else 0) lo len := by
  induction len with
  | zero => exact Nat.le_refl _
  | succ n ih =>
    rw [unitSum,unitSum]
    apply Nat.add_le_add ih
    split
    · rename_i e
      rw [if_pos (h _ e)]
      exact Nat.le_refl _
    exact Nat.zero_le _

theorem betweenBits (p q : Nat → Prop) (h : ∀ i, p i → q i) (lo len n : Nat)
    (low : unitSum (fun i => if p i then 1 else 0) lo len ≤ n)
    (high : n ≤ unitSum (fun i => if q i then 1 else 0) lo len) :
    ∃ pick : Nat → Prop, unitSum (fun i =>
      if (pick i ∧ p i) ∨ (¬pick i ∧ q i) then 1 else 0) lo len = n := by
  induction len generalizing n with
  | zero => exact ⟨p,Nat.le_antisymm low high⟩
  | succ len ih =>
    rw [unitSum] at low high
    let a := unitSum (fun i => if p i then 1 else 0) lo len
    let b := unitSum (fun i => if q i then 1 else 0) lo len
    have ord : a ≤ b := bitMono p q h lo len
    let r := if p (lo+len) then 1 else 0
    let s := if q (lo+len) then 1 else 0
    change a + r ≤ n at low
    change n ≤ b + s at high
    let last := if n ≤ b + r then r else s
    have step : s ≤ 1 := by dsimp only [s]; split <;> decide
    have bounds : a ≤ n - last ∧ n - last ≤ b ∧ n - last + last = n := by
      dsimp only [last]
      split <;> omega
    obtain ⟨pick,e⟩ := ih _ bounds.1 bounds.2.1
    let choose := fun i => if i = lo+len then n ≤ b+r else pick i
    let val := fun (w : Nat → Prop) i => if (w i ∧ p i) ∨ (¬w i ∧ q i) then 1 else 0
    have same (k : Nat) (m : k ≤ len) : unitSum (val choose) lo k = unitSum (val pick) lo k := by
      induction k with
      | zero => rfl
      | succ k prev =>
        rw [unitSum,unitSum,prev (by omega)]
        simp only [val,choose,if_neg (show lo+k ≠ lo+len by omega)]
    have endVal : val choose (lo+len) = last := by
      by_cases z : n ≤ b+r <;> simp [val,choose,last,z,r,s] <;> simp_all [r]
    refine ⟨choose,?_⟩
    change unitSum (val choose) lo (len+1) = n
    change unitSum (val pick) lo len = n-last at e
    rw [unitSum,same len (Nat.le_refl _),e,endVal,bounds.2.2]
end Family
end Cross
end Missing
end Bundle
end Gap
end Archive
end Revision
end Path
end Succession
end IdentityCheck
end Posting
end History
end Obligations.Audit.FiniteConsistency
