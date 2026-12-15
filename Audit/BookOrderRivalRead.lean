import Audit.BookOrderRivalProof
namespace Obligations.Audit.BookFill.Sales.Timed.OrderAudit
open Consistency Composition BookReadings BookChronology Identity Events Surety Origin
variable {P I K : Type} [DecidableEq P]
namespace Timeline
namespace Rival
open ClaimTransfer.Priority
variable {a : Archive P} {rows : List (Notice String)}
variable (ds : I → Draft a rows) (policy : Policy P)
    (vs : I → Input P) (ids : List I)
variable (gs : I → DealFacts String P) (reviews : I → BookFill.Review P)
  (outs : I → Report P)
local notation "keysAt" => keyOf vs (reference ∘ vs)

def extract (v : Input P) (g : DealFacts String P) (t : Parsed P) : Case P :=
  ⟨t.p,allocate (Summary.pool t.p t.data) t.n,v.deal,t.data.first.sold.day,v.cut,g⟩

noncomputable def source (i : I) : Case P :=
  let d := (applyPolicy (fun i => (ds i).trial) policy i).book
  ⟨d.p,allocate (Summary.pool d.p (ds i).data) (ds i).gross,(ds i).deal,
    (ds i).data.first.sold.day,d.cut,(ds i).facts⟩

def checkRow (j : Journal String P) (rows : List (Notice String)) (v : Input P)
    (g : DealFacts String P) (review : BookFill.Review P) (out : Report P) :=
  match parse j rows v with
  | none => false
  | some t => match assess (extract v g t) review with
    | .ok (some r) => decide (r = out)
    | _ => false

def check (j : Journal String P) (rows : List (Notice String)) (vs : I → Input P)
    (ids : List I) (gs : I → DealFacts String P) (reviews : I → BookFill.Review P)
    (outs : I → Report P) :=
  (Portfolio.fullCheck j rows vs ids).map fun pass =>
    pass && ids.all fun i => checkRow j rows (vs i) (gs i) (reviews i) (outs i)

theorem row_exact (h : filed ds policy vs) (g : ∀ i, gs i = (ds i).facts) (i : I) :
    checkRow a.journal rows (vs i) (gs i) (reviews i) (outs i) = true ↔
      reconciled (source ds policy i) (reviews i) (outs i) := by
  rw [← exact_result,checkRow,read_filed ds policy vs h i]
  simp only [extract,(h i).2.2.1,(h i).2.2.2.2.2.1,g i]
  unfold source
  cases assess _ (reviews i) with
  | error _ => simp
  | ok r => cases r <;> simp

theorem checked105 (h : filed ds policy vs) (cover : ∀ i, i ∈ ids)
    (g : ∀ i, gs i = (ds i).facts) :
    check a.journal rows vs ids gs reviews outs = some true ↔
    Portfolio.faithful ds policy vs ids ∧
      ∀ i, reconciled (source ds policy i) (reviews i) (outs i) := by
  rw [← Portfolio.literal105 ds policy vs ids h cover]
  unfold check
  cases Portfolio.fullCheck a.journal rows vs ids with
  | none => simp
  | some b =>
    simp only [Option.map,Option.some.injEq,Bool.and_eq_true,List.all_eq_true,
      row_exact ds policy vs gs reviews outs h g]
    exact and_congr_right (fun _ => ⟨fun f i => f i (cover i),fun f i _ => f i⟩)
end Rival
end Timeline
end Obligations.Audit.BookFill.Sales.Timed.OrderAudit
