import Audit.BookOptionCoverThree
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

theorem off (cover : Rep) (i : Req) (bad : ¬ Rel i) : i.2 = (paragraph Tag.suit,()) := by
  obtain ⟨⟨u,hu⟩,q,⟨⟩⟩ := i
  cases e : selectTag q with
  | some k =>
    cases selected q k e
    cases k <;> first | rfl | exact False.elim (bad (fun f => by contradiction))
  | none =>
    exfalso
    apply bad
    intro free
    have m : q ∈ roots3 :=
      List.mem_filter.mpr ⟨ParagraphReview.covers _, (Bool.and_eq_true ..).mpr
        ⟨free,by simp [e]⟩⟩
    obtain ⟨ys,hy,eq⟩ := cover q m u.history
    apply BookJointChoice.bind_mem.mpr
    refine ⟨ys,hy,List.mem_map.mpr ⟨q,m,?_⟩⟩
    have same : inputs R F ((AtD) ys) (index R (q,())) =
        inputs R F (assess u r) (index R (q,())) := by
      unfold inputs
      rw [← show (F).facts (index R (q,())) u.history = (F).facts (index R (q,())) ((AtD) ys).history from eq]
      rfl
    exact congrArg (fun t => (⟨.inr (index R (q,())),t⟩ :
      BookCoherence.Key R P (Option SuretyConsistency.FilingBounds))) same

theorem distinctSuit (q : Paragraph) (h : q ≠ paragraph Tag.suit) : index R (q,()) ≠ U := by
  intro e
  have l : leader q = paragraph Tag.suit := congrArg (number R) e
  apply h
  have g := no_extra_alias q
  rw [l] at g
  exact (selected q .suit g.symm).symm

end Obligations.Audit.BookOptionCover
