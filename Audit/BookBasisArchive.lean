import Audit.BookBasisRaw
namespace Obligations.Audit.BookBasis
open BookFill
open Consistency Composition Paragraphs ParagraphSources RegistryIdentity BookReadings BookChronology
open BookSuretyPayment
open Surety (Moment ConsecutivePayments PostedPayments)
variable {Id Party X : Type} {V : X → Type}
variable [DecidableEq Id] [DecidableEq Party]
variable (p : ConsecutivePayments Id Party) (out : PostedPayments Id Party)
  (a b other : Nat) (cut : Moment) (day amount : Nat)
  (terms : Terms) (r : Profile) (s : Supply Id Party V missing)
local notation "D" => rest terms s
local notation "R" => refsAt (location p cut day D)
local notation "W" => whole p out a b other cut day amount D
local notation "F" => BookColumns.book R W
local notation "U" => index R (paragraph Tag.suit,())
local notation "AtD" => fun xs => assess (stamp cut day xs) r
set_option maxHeartbeats 1500000
local notation "G" => works R (BookColumns.plan R W) (histories cut day) r
local notation "B" => fun xs n => lo amount (summaryOf out cut day xs) ≤ n ∧ n ≤ hi amount (summaryOf out cut day xs)
set_option maxRecDepth 8192
local notation "P" => BookColumns.plan R W
local notation "B₀" => stamp cut day ([] : Lawsuits Id Party)

open ParagraphFields
local notation "Keys" => BookSuretyPayment.Key ⊕ X
local notation "Rows" => Paragraph → List (Report (Keys) (Value V))

open BookFill.Identity

def makeCase (h₁ : out.file.loan.id = p.opening.loan.id)
    (h₂ : out.file.terms.id = p.opening.terms.id)
    (h₃ : due p p.opening = .ok a) (h₄ : due p (first p) = .ok b)
    (h₅ : b ≤ a) (h₆ : out.file.collectiblePrincipal day p.demand none p.imputation = .ok amount)
    (h₇ : staticRows s) (h₈ : G) : Case Id Party r :=
  ⟨X,V,p,out,a,b,other,cut,day,amount,terms,s,h₁,h₂,h₃,h₄,h₅,h₆,h₇,h₈⟩

def docketMark (h : Assessment (Lawsuits Id Party) Unit) :
    (Keys) → Option SuretyConsistency.FilingBounds
  | .inl .surviving => some (docket out cut day amount h.history).history
  | _ => none

def archive := BookCoherence.uniform R P (docketMark (X := X) out cut day amount) r (histories cut day)

theorem oneFile (debt : out.file.loan.id = p.opening.loan.id)
    (undertaking : out.file.terms.id = p.opening.terms.id)
    (before : due p p.opening = .ok a) (after : due p (first p) = .ok b)
    (ord : b ≤ a) (now : out.file.collectiblePrincipal day p.demand none p.imputation = .ok amount)
    (fixed : staticRows s) (xs : Lawsuits Id Party) :
    archive p out a b other cut day amount terms r s ↔
      atFile p out a b other cut day amount terms r s xs := by
  rw [← anchor105 p out a b other cut day amount terms r s ord fixed xs]
  constructor
  · intro h
    exact BookCoherence.pointwise _ _ _ _ _ h
  intro h
  let d := makeCase p out a b other cut day amount terms r s debt undertaking before after ord now fixed h
  have eq : docketMark (X := X) out cut day amount = byDocket d := by
    funext u k
    cases k with
    | inl k => cases k <;> rfl
    | inr => rfl
  unfold archive
  rw [eq]
  exact one_archive105 d

theorem archive105 (debt : out.file.loan.id = p.opening.loan.id)
    (undertaking : out.file.terms.id = p.opening.terms.id)
    (before : due p p.opening = .ok a) (after : due p (first p) = .ok b)
    (ord : b ≤ a) (now : out.file.collectiblePrincipal day p.demand none p.imputation = .ok amount)
    (fixed : staticRows s) (eqV : Equality V)
    (valid : validAt R P B₀ r) (rows : Rows) (exactRows : lists R W B₀ r rows)
    (ks : List (Keys)) (enough : covered rows ks) :
    archive p out a b other cut day amount terms r s ↔ Nonempty (Full V) ∧ passes eqV ks rows = true := by
  rw [oneFile p out a b other cut day amount terms r s debt undertaking before after ord now fixed [],
    ← anchor105 p out a b other cut day amount terms r s ord fixed []]
  exact raw105 p out a b other cut day amount terms r s eqV ord fixed valid rows exactRows ks enough

end Obligations.Audit.BookBasis
