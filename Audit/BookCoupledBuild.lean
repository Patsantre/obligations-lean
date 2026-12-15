import Audit.BookCoupledRead
namespace Obligations.Audit.BookCoupled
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
set_option maxHeartbeats 3000000
local notation "G" => works R (BookColumns.plan R W) (histories cut day) r
local notation "B" => fun xs n => lo amount (summaryOf out cut day xs) ≤ n ∧ n ≤ hi amount (summaryOf out cut day xs)
set_option maxRecDepth 8192
local notation "P" => BookColumns.plan R W
local notation "B₀" => stamp cut day ([] : Lawsuits Id Party)


open ParagraphFields BookCoherence
local notation "Keys" => BookSuretyPayment.Key ⊕ X
local notation "Mark" => BookBasis.docketMark (X := X) out cut day amount
local notation "Hist" => Lawsuits Id Party
local notation "At" => stamp cut day
local notation "Sig" => fun xs : Hist => Assessment.history (docket out cut day amount xs)
local notation "Inputs" => fun j xs => inputs R F ((AtD) xs) j

local notation "Rule" => permits p out a b other cut day amount terms s
set_option quotPrecheck false
local notation "Valid" => (∀ u, histories cut day u → validAt R P u r)
local notation "Archive" => BookBasis.archive p out a b other cut day amount terms r s
local notation "Worlds" => World R P (Option SuretyConsistency.FilingBounds)

theorem combine105 (v : Valid) (o : Full V)
    (h : coordinated (Sig) (Inputs) ((Rule) o)) : Archive := by
  obtain ⟨n,ans,same,repeatable,fit⟩ := h
  let sheets := fun u : Assessment (Hist) Unit =>
    IdentityCompact.combine R F (setSurviving o (n u.history))
      (fun j => some (ans j u.history))
  apply BookCoherence.join R P (Mark) r (histories cut day) o v sheets
  · intro u hu i _
    rw [show u = (At) u.history from hu]
    have f := fit u.history (index R i)
    exact ⟨_,f.1,(IdentityCompact.split ..).mpr ⟨f.2,fun _ => rfl⟩⟩
  rintro u a₁ z a₂ (k|j) e
  · cases k with
    | inr => rfl
    | inl k =>
      cases k <;> first | rfl | skip
      have eq : some ((Sig) u.history) = some ((Sig) z.history) := e
      exact congrArg some (same _ _ (Option.some.inj eq))
  rw [show u = (At) u.history from a₁,show z = (At) z.history from a₂] at e
  exact congrArg some (repeatable j u.history z.history e)

theorem dynamic :
    (Archive) ↔ (Valid) ∧ ∃ o : Full V, coordinated (Sig) (Inputs) ((Rule) o) := by
  constructor
  · intro h
    exact ⟨h.1,unpack _ _ _ _ _ _ _ _ _ _ _ h⟩
  rintro ⟨v,o,h⟩
  exact combine105 _ _ _ _ _ _ _ _ _ _ _ v o h

end Obligations.Audit.BookCoupled
