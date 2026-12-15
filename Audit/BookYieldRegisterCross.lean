import Audit.BookYieldRegisterShared
namespace Obligations.Audit.BookYieldRegister
open BookNamedBond (Scenario consistent)
open BookPrioritySheet BookChoiceGroups BookRemedies BookFill
open PersonalLiquidationConsistency (Sequence)
open PartialPerformanceConsistency
open BookFill.ChargeTests BookSuretyPayment ParagraphSources Paragraphs
set_option maxHeartbeats 5000000
set_option maxRecDepth 8192
set_option quotPrecheck false
variable (part objected intact yes : Bool) (seq : Sequence) (delta : Int)
variable (f : File) (g : Option Pick) (a : Account) (m : Menu)
variable (mail : BookChoiceGroups.Mail) (gs : Grants)
variable (x : Case) (xs : List Case) (detail : Bool) (prices : BookCostRegister.Prices) (limit : BookActRegister.Horizon)


open InterestForUse PaymentComponents
open CurrencyClause (Medium)
local notation "Sheet" => shared part objected intact yes seq delta f g a m mail gs x xs detail prices limit

def rateGap (y : Row) := ∃ u b, y = some (u,b,Posting.failed .rateMissing)

theorem atPrice105 (h : Sheet) (w : Case) (mem : w ∈ x :: xs)
    (newer later : Bool) (d : Nat) (u : Medium) (n : Nat) (pos : 0 < n)
    (known : price w newer d = some (.pay u n pos)) :
    result x newer later d = some (u,raised w.2 later d,post w.2 later n d) := by
  have e := congrArg Prod.snd (((together105 ..).mp h).2 w mem)
  change result x = result w at e
  rw [e,result,known]
  rfl

local notation "atAmount" => atPrice105 part objected intact yes seq delta f g a m mail gs x xs detail prices limit

theorem missing105 (h : Sheet) (w : Case) (mem : w ∈ x :: xs)
    (newer later : Bool) (d : Nat) (u : Medium) (n : Nat) (pos : 0 < n)
    (known : price w newer d = some (.pay u n pos)) :
    rateGap (result x newer later d) ↔ active w.2 later d ∧
      (∃ k, w.2.cap.base (debt w.2 n) = .ok k) ∧
      ∃ i, w.2.start < i ∧ i ≤ d ∧ missing (regime w.2 later) (w.2.calendar i) := by
  rw [← missingExact w.2 later n d pos,atAmount h w mem newer later d u n pos known]
  simp [rateGap]

theorem sameEligibility (v : Version) (n m : Nat) :
    (∃ k, v.cap.base (debt v n) = .ok k) ↔ ∃ k, v.cap.base (debt v m) = .ok k := by
  cases v.cap with
  | noClause => simp [Capitalization.base]
  | stipulated a k =>
    cases a <;> by_cases p : k ≤ v.prior <;> simp [Capitalization.base,p,debt]

theorem persists105 (h : Sheet) (w : Case) (mem : w ∈ x :: xs)
    (p q later : Bool) (d e : Nat) (le : d ≤ e) (u : Medium)
    (n next : Nat) (pos : 0 < n) (more : 0 < next)
    (first : price w p d = some (.pay u n pos))
    (second : price w q e = some (.pay u next more))
    (gap : rateGap (result x p later d)) : rateGap (result x q later e) := by
  have miss := missing105 part objected intact yes seq delta f g a m mail gs x xs detail prices limit h w mem
  obtain ⟨⟨lt,on⟩,b,i,fromStart,toDay,r⟩ := (miss p later d u n pos first).mp gap
  exact (miss q later e u next more second).mpr ⟨⟨Nat.lt_of_lt_of_le lt le,on⟩,
    (sameEligibility w.2 n next).mp b,i,fromStart,Nat.le_trans toDay le,r⟩

theorem payment105 (h : Sheet) (w : Case) (mem : w ∈ x :: xs)
    (newer later : Bool) (d : Nat) (u : Medium) (n : Nat) (pos : 0 < n)
    (known : price w newer d = some (.pay u n pos)) (k extra : Nat) (left : Debt) (b : Bool)
    (booked : result x newer later d = some (u,b,Posting.booked k left extra)) :
    left.total + w.2.paid = (debt w.2 n).total + k + extra ∧
    (b = true ↔ active w.2 later d ∧ ∃ z, w.2.cap.base (debt w.2 n) = .ok z ∧ n < z) := by
  rw [atAmount h w mem newer later d u n pos known] at booked
  simp only [Option.some.injEq,Prod.mk.injEq] at booked
  rw [← booked.2.1]
  exact ⟨conservation w.2 later n d k extra left booked.2.2,raisedExact w.2 later n d⟩

end Obligations.Audit.BookYieldRegister
