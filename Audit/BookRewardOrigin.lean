import Audit.BookWindowTests
import Audit.BookPartiesUnknown
import Audit.FormationCheck
import Obligations.Formation
namespace Obligations.Audit.BookReward
open Formation
open Surety (Moment)
open ClaimTransfer.Statutory (Evidence)
variable {P : Type}

/- Гл. 1 § 1 п. 2, с. 14–15. Временная схема двух примеров — реконструкция.
Первое событие — объявление либо содержание за свой счёт.
Второе — находка данным лицом на условиях объявления либо возврат хозяину. -/
inductive Kind where
  | reward | expenses
  deriving DecidableEq

def basis : Kind → Ground
  | .reward => .otherTransaction .create
  | .expenses => .otherFact "232"

structure File (P : Type) where
  ref : String
  debtor : P
  amount : Nat
  start : Moment
  finish : Moment
  first : Evidence
  result : P → Evidence

def origin (f : File P) (k : Kind) (id : String) (p : P) : Origin P :=
  ⟨⟨f.ref,id,f.debtor,p⟩,f.amount,basis k,f.start,f.finish,f.first,f.result p⟩

theorem confirmed (f : File P) (k : Kind) (id : String) (p : P) (cut seen : Moment) :
    assess (origin f k id p) cut seen = some true ↔
      f.finish.before f.start = false ∧ cut.before f.finish = false ∧
      seen.before cut = false ∧ f.first.atTime seen = some true ∧
      (f.result p).atTime seen = some true := by
  rw [Formation.exact]
  have rule : "232" ≠ "" := by decide
  cases k <;> simp [established,origin,basis,Ground.creates,rule]

theorem sameKey [DecidableEq P] (f g : File P) (a b : String) (p q : P) :
    let x := origin f .reward a p
    let y := origin g .expenses b q
    (FormationCheck.lookup [x,y] x.target = .ok x ∧
      FormationCheck.lookup [x,y] y.target = .ok y) ↔ x.target ≠ y.target := by
  intro x y
  have ne : x ≠ y := by
    intro e
    have := congrArg Origin.ground e
    change Ground.otherTransaction .create = Ground.otherFact "232" at this
    contradiction
  rw [FormationCheck.lookup_iff, FormationCheck.lookup_iff]
  constructor
  · intro h eq
    exact ne (h.2.2.2 x (.head _) eq)
  intro h
  constructor
  · refine ⟨.head _,rfl,?_⟩
    intro z hz e
    simp at hz
    rcases hz with rfl|rfl
    · rfl
    · exact False.elim (h e.symm)
  refine ⟨.tail _ (.head _),rfl,?_⟩
  intro z hz e
  simp at hz
  rcases hz with rfl|rfl
  · exact False.elim (h e)
  · rfl

end Obligations.Audit.BookReward
