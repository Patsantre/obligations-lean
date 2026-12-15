import Audit.BookOrderVoucherJoint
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

def orientLot (v : Input P) (x : Lot) : Edge :=
  let step := comparison v.deal.effective (reference v) x
  if precedes v.debt early v.deal.effective x then step else (step.2,step.1)

def orderFor (v : Input P) (xs : List Lot) :=
  xs.map (orientLot early v) ++
    sequenceEdges ((firstLots v.debt early v.deal.effective xs ++
      lastLots v.debt early v.deal.effective xs).map cash)

def forced (j : Journal String P) (rows : List (Notice String)) (vs : I → Input P)
    (ids : List I) (early : Early) :=
  ids.bind fun i => match parse j rows (vs i) with
    | none => []
    | some t => orderFor early (vs i) t.data.lots

def edges := ids.bind fun i => orderFor early (vs i) (ds i).data.lots

theorem forced_exact (h : filed ds policy vs) :
    forced a.journal rows vs ids early = edges ds vs ids early := by
  simp only [forced,read_filed ds policy vs h,edges]

variable (r : Relation)
def respectsAll (es : List Edge) := ∀ e ∈ es, r e = true

theorem join (xs ys : List Edge) :
    respectsAll r (xs ++ ys) ↔ respectsAll r xs ∧ respectsAll r ys := by
  constructor
  · intro h
    exact ⟨fun _ m => h _ (List.mem_append_of_mem_left _ m),
      fun _ m => h _ (List.mem_append_of_mem_right _ m)⟩
  rintro ⟨f,g⟩
  induction xs with
  | nil => exact g
  | cons x xs ih =>
    intro e m
    rcases List.mem_cons.mp m with rfl|a
    · exact f _ (.head _)
    exact ih (fun _ m => f _ (.tail _ m)) e a

theorem witnessed (ok : chronological r) (order : respectsAll r (edges ds vs ids early))
    (i : I) (m : i ∈ ids) (x : Lot) (a : x ∈ (ds i).data.lots) :
    r (comparison (vs i).deal.effective (reference (vs i)) x) =
      precedes (vs i).debt early (vs i).deal.effective x := by
  have required := order (orientLot early (vs i) x) ((Composition.member_bind ..).mpr
    ⟨i,m,List.mem_append_of_mem_left _ (List.mem_map_of_mem _ a)⟩)
  unfold orientLot at required
  dsimp only at required
  split at required
  · rename_i h; rw [h]; exact required
  rename_i h
  rw [Bool.eq_false_iff.mpr h]
  exact reverse ok.1 _ _ required
end Slices.Vouchers
end Timeline
end Obligations.Audit.BookFill.Sales.Timed.OrderAudit
