import Audit.BookOrderRivalPath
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
variable (paths : I → DebtPath P)
local notation "keysAt" => keyOf vs (reference ∘ vs)

def linkRow (j : Journal String P) (rows : List (Notice String)) (v : Input P)
    (g : DealFacts String P) (review : BookFill.Review P) (out : Report P) (path : DebtPath P) :=
  match parse j rows v with
  | none => false
  | some t => continues (extract v g t) review out path

def auditPath (j : Journal String P) (rows : List (Notice String)) (vs : I → Input P)
    (ids : List I) (gs : I → DealFacts String P) (reviews : I → BookFill.Review P)
    (outs : I → Report P) (paths : I → DebtPath P) :=
  (check j rows vs ids gs reviews outs).map fun pass =>
    pass && ids.all fun i => linkRow j rows (vs i) (gs i) (reviews i) (outs i) (paths i)

def whole :=
  Portfolio.faithful ds policy vs ids ∧
  (∀ i, reconciled (source ds policy i) (reviews i) (outs i)) ∧
  (∀ r ok, confirmedReplies ds policy vs outs r ok) ∧
  ∀ i, connected (source ds policy i) (reviews i) (paths i)

theorem path105 (h : filed ds policy vs) (cover : ∀ i, i ∈ ids)
    (g : ∀ i, gs i = (ds i).facts) (auth : aligned ds policy) :
    auditPath a.journal rows vs ids gs reviews outs paths = some true ↔
      whole ds policy vs ids reviews outs paths := by
  have eq (i) : linkRow a.journal rows (vs i) (gs i) (reviews i) (outs i) (paths i) =
      continues (source ds policy i) (reviews i) (outs i) (paths i) := by
    rw [linkRow,read_filed ds policy vs h i]
    simp only [extract,(h i).2.2.1,(h i).2.2.2.2.2.1,g i,source]
  have yes (b : Option Bool) (x : Bool) :
      b.map (fun p => p && x) = some true ↔ b = some true ∧ x = true := by
    cases b <;> simp
  rw [auditPath,yes,rival105 ds policy vs ids gs reviews outs h cover g auth,List.all_eq_true]
  constructor
  · rintro ⟨⟨real,hit,replies⟩,links⟩
    refine ⟨real,hit,replies,fun i => (path_exact _ _ _ _ (hit i)).mp ?_⟩
    rw [← eq]
    exact links i (cover i)
  rintro ⟨real,hit,replies,links⟩
  refine ⟨⟨real,hit,replies⟩,fun i _ => ?_⟩
  rw [eq,path_exact _ _ _ _ (hit i)]
  exact links i
end Rival
end Timeline
end Obligations.Audit.BookFill.Sales.Timed.OrderAudit
