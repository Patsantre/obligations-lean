import Audit.BookOrderRivalTable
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
variable (paths : I → DebtPath P) (portionId : I → String)

abbrev Ref := Debt String × String
abbrev Wire (P : Type) := String × Moment × Option P × Nat

def winners := ids.map fun i =>
  ((((vs i).debt,portionId i) : Ref),(outs i).risk.earlier)

def wires := ids.bind fun i =>
  let g := gs i
  let d := (vs i).debt
  let paid : Wire P := (portionId i,g.paidOn,some g.third.purchaser,g.toRival)
  let prior : Wire P := (portionId i,g.received,none,g.payment)
  [((d,g.receipt),prior),((d,(reviews i).receipt),paid)]

def decisions := ids.map fun i =>
  ((((vs i).debt,(reviews i).receipt),(vs i).cut),(outs i))

def grants := ids.bind fun i =>
  let g := gs i
  let part : Ref := ((vs i).debt,portionId i)
  let first := (outs i).risk.earlier
  let later : Grant String P := ⟨g.rival,g.third.purchaser,g.third.acquired,0⟩
  [((part,first.deal),first),((part,later.deal),later)]

def common :=
  Table.coherent (winners vs ids outs portionId) ∧
  Table.coherent (grants vs ids gs outs portionId) ∧
  Table.coherent (wires vs ids gs reviews portionId) ∧
  Table.coherent (decisions vs ids reviews outs)

def sameBook :=
  Table.test (winners vs ids outs portionId) &&
  Table.test (grants vs ids gs outs portionId) &&
  Table.test (wires vs ids gs reviews portionId) &&
  Table.test (decisions vs ids reviews outs)

theorem common_exact :
    sameBook vs ids gs reviews outs portionId = true ↔ common vs ids gs reviews outs portionId := by
  simp only [sameBook,common,Bool.and_eq_true,Table.exact_test,and_assoc]

def crossCheck (j : Journal String P) (rows : List (Notice String)) (vs : I → Input P)
    (ids : List I) (gs : I → DealFacts String P) (reviews : I → BookFill.Review P)
    (outs : I → Report P) (paths : I → DebtPath P) (portionId : I → String) :=
  (auditPath j rows vs ids gs reviews outs paths).map fun pass =>
    pass && sameBook vs ids gs reviews outs portionId

theorem common105 (h : filed ds policy vs) (cover : ∀ i, i ∈ ids)
    (g : ∀ i, gs i = (ds i).facts) (auth : aligned ds policy) :
    crossCheck a.journal rows vs ids gs reviews outs paths portionId = some true ↔
      whole ds policy vs ids reviews outs paths ∧ common vs ids gs reviews outs portionId := by
  rw [← path105 ds policy vs ids gs reviews outs paths h cover g auth,← common_exact]
  unfold crossCheck
  cases auditPath a.journal rows vs ids gs reviews outs paths <;> simp
end Rival
end Timeline
end Obligations.Audit.BookFill.Sales.Timed.OrderAudit
