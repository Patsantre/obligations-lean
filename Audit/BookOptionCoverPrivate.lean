import Audit.BookOptionCoverIndex
namespace Obligations.Audit.BookOptionCover
open Consistency Composition Paragraphs ParagraphFields RegistryIdentity LocalVariants BookReadings
set_option maxRecDepth 8192
set_option maxHeartbeats 2500000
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
local notation "W" => BookSuretyPayment.whole p out a b other cut day amount D
local notation "F" => BookColumns.book R W
local notation "U" => index R (paragraph Tag.suit,())
local notation "AtD" => fun xs => assess (stamp cut day xs) r
set_option maxHeartbeats 3000000
local notation "G" => works R (BookColumns.plan R W) (BookChronology.histories cut day) r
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


set_option quotPrecheck false
local notation "Scope" => @BookChronology.histories Id Party cut day
local notation "Req" => Subtype (Scope) × (Paragraph × Unit)
local notation "Loc" => keyOf R P (Mark) r (Scope)
local notation "Worlds" => World R P (Option SuretyConsistency.FilingBounds)
local notation "Eligible" => variableAt R (Scope)
local notation "Wr" => BookGround.wrote R P (Mark) r (Scope)
local notation "Val" => ∀ u, (Scope) u → validAt R P u r

variable (hs : List (Lawsuits Id Party))
local notation "Js" => batch p out a b other cut day amount terms r s hs
local notation "Rep" => represented p out a b other cut day amount terms s hs
local notation "Rel" => relevant R P (Mark) r (Scope) (Js)

def quiet := ∀ q : Paragraph, q ≠ paragraph Tag.suit →
  ∀ x, (P).write (q,()) x (.inl .surviving) = none

theorem exclusive (silent : quiet p out a b other cut day amount terms s)
    (w : Worlds) (i j : Req) (t : Option SuretyConsistency.FilingBounds)
    (x y : Option Nat) (f : Wr i w (.inl .surviving) t x)
    (g : Wr j w (.inl .surviving) t y) : x = y := by
  have get (q : Req) (z : Option Nat) (h : Wr q w (.inl .surviving) t z) :
      ∃ n : Nat, z = some n ∧ ∃ xs, some ((Sig) xs) = t ∧
        (atHistory R P (Mark) r ((At) xs) w (.inr U)) = some n := by
    obtain ⟨⟨u,hu⟩,k,⟨⟩⟩ := q
    obtain ⟨eq,_,v,e,_,l⟩ := h
    by_cases suit : k = paragraph Tag.suit
    · subst k
      refine ⟨v,(Option.some.inj l).symm,u.history,eq,?_⟩
      change atHistory R P (Mark) r u w (.inr U) = some v at e
      exact (show u = (At) u.history from hu) ▸ e
    exact False.elim (Option.noConfusion ((silent k suit v).symm.trans l))
  obtain ⟨n,rfl,xs,a₁,e⟩ := get i x f
  obtain ⟨m,rfl,ys,a₂,d⟩ := get j y g
  have same : (Inputs) U xs = (Inputs) U ys := by
    have z := Option.some.inj (a₁.trans a₂.symm)
    change docket out cut day amount xs = docket out cut day amount ys
    exact congrArg (fun b => (⟨b,cut,⟨day,cut.withinDay⟩,()⟩ :
      Assessment SuretyConsistency.FilingBounds Unit)) z
  have e' : atHistory R P (Mark) r ((At) xs) w (.inr U) =
      atHistory R P (Mark) r ((At) ys) w (.inr U) :=
    congrArg (fun v => w ⟨.inr U,v⟩) same
  exact e.symm.trans (e'.trans d)

end Obligations.Audit.BookOptionCover
