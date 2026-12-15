import Audit.BookOrderVoucherOrder
namespace Obligations.Audit.BookFill.Sales.Timed.OrderAudit
open Consistency Composition BookReadings BookChronology Identity Events Surety Origin
variable {P I K : Type} [DecidableEq P]
namespace Timeline
namespace Slices.Vouchers
variable {a : Archive P} {rows : List (Notice String)}
variable (ds : I → Draft a rows) (policy : Policy P)
    (vs : I → Input P) (ids : List I)
variable (gs : I → DealFacts String P) (reviews : I → BookFill.Review P)
  (outs : I → Rival.Report P)
variable (paths : I → DebtPath P) (portionId : I → String)
variable (start : I → Nat) (extra : List (Offer P)) (face : Debt String → Nat)
open Subsidiary (Portion)
variable (early : Early) (docs : List (Voucher P))
local notation "keysAt" => keyOf vs (reference ∘ vs)
local notation "done" => documented ds policy vs ids gs reviews outs paths portionId start extra face early docs

theorem filter_agrees (xs : List Lot) (f g : Lot → Bool)
    (h : ∀ x ∈ xs, f x = g x) : xs.filter f = xs.filter g := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    rw [List.filter_cons,List.filter_cons,h _ (.head _),ih (fun _ m => h _ (.tail _ m))]

theorem explains_rows (h : filed ds policy vs) (cover : ∀ i, i ∈ ids)
    (rowsOk : requirements vs ids gs reviews outs start face early docs (snapshot ds policy))
    (r : Relation) (ok : chronological r) (order : respectsAll r (edges ds vs ids early)) :
    explains ds keysAt r := by
  intro i
  have eq := (rowsOk.2.2 i).1
  unfold observations observe keyOf
  rw [(h i).2.2.2.2.2.1]
  refine Eq.trans (congrArg total (filter_agrees (ds i).data.lots _
    (precedes (vs i).debt early (ds i).deal.effective) ?_)) ?_
  · intro x m
    rw [decide_event _ _ r ok]
    have w := witnessed ds vs ids early r ok order i (cover i) x m
    rw [(h i).2.2.2.2.2.1] at w
    exact w
  rw [(h i).2.2.2.2.2.1] at eq
  exact eq

def scheduled :=
  ∃ order, Portfolio.Reorder (Portfolio.unique vs ids) order ∧
    ∃ (r : Relation) (ok : explains ds keysAt r), chronological r ∧
      respectsAll r (Portfolio.demands vs order) ∧ respectsAll r (edges ds vs ids early) ∧
      JointlyRealizable (Fixed.shared (chosen ds keysAt r ok) policy (fun _ _ => true = true)) ∧
      ∀ i ∈ order, Portfolio.literal (proposed ds policy i).pool.surety 0
        (Portfolio.signedSales ds policy vs r ok (Portfolio.group vs order i))

def admits (j : Journal String P) (rows : List (Notice String)) (vs : I → Input P)
    (ids : List I) (early : Early) :=
  (Portfolio.arrangements (Portfolio.unique vs ids)).any fun order =>
    Portfolio.strictEnough (entry j rows vs) vs order &&
      Timeline.possible (Portfolio.demands vs order ++ forced j rows vs ids early) (fun _ => true)
end Slices.Vouchers
end Timeline
end Obligations.Audit.BookFill.Sales.Timed.OrderAudit
