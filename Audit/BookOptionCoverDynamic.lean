import Audit.BookOptionCoverPrivate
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

local notation "Quiet" => quiet p out a b other cut day amount terms s

theorem shield105 (cover : Rep) (silent : Quiet) : shield R P (Mark) r (Scope) (Js) := by
  intro w _ i j k t x y l g ne notRelevant u reply
  have eq := off p out a b other cut day amount terms r s hs cover i notRelevant
  obtain ⟨file,z⟩ := i
  change z = _ at eq
  subst z
  by_cases last : k = Sum.inl BookSuretyPayment.Key.surviving
  · subst k
    exact False.elim (ne (exclusive _ _ _ _ _ _ _ _ _ _ _ silent w _ _ t x y l g))
  obtain ⟨rfl,on,n,_,_,hit⟩ := l
  obtain ⟨m,_,_,outcome⟩ := reply on
  apply outcome k x
  rcases k with k|k
  · cases k <;> first | exact hit | contradiction
  exact hit

theorem active105 : ∀ u, (Scope) u → ∀ i, (P).active i u = true := by
  intro u _ i
  exact BookFill.active p out a b other cut day amount terms s i.1 u

local notation "PlanCert" => BookGround.certified R P (Mark) r (Scope)
local notation "Used" => BookGround.portion R P (Mark) r (Scope)
theorem reduce105 (initial : Worlds) (v : Val) (cover : Rep) (silent : Quiet) :
    ∃ qs : List (Req), qs.length ≤ 3 * hs.length +
      2 * ((total (menu R P initial) (Js) + 1) * (total (menu R P initial) (Js) + 1)) ∧
      (PlanCert ↔ ∃ w, Used qs w) := by
  rw [←size105 p out a b other cut day amount terms r s hs]
  exact core R P (Mark) r (Scope) initial (Js) ⟨B₀,rfl⟩ (active105 p out a b other cut day amount terms s) v
    (proper105 p out a b other cut day amount terms r s hs) (shield105 p out a b other cut day amount terms r s hs cover silent)

end Obligations.Audit.BookOptionCover
