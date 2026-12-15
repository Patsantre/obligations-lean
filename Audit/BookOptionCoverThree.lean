import Audit.BookOptionCoverCore
import Audit.BookEffectivePatch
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

def roots3 := ParagraphReview.paragraphs.filter fun q =>
  BookEnumerate.flexible (leader q) && (selectTag q).isNone

theorem three : roots3 = [⟨.security,4⟩,⟨.security,19⟩,⟨.security,21⟩] := by rfl

def batch (hs : List (Hist)) :=
  hs.bind fun xs => roots3.map fun q => Loc (⟨(At) xs,rfl⟩,(q,()))

variable (hs : List (Lawsuits Id Party))
local notation "Js" => batch p out a b other cut day amount terms r s hs

theorem proper105 : proper R P (Mark) r (Scope) (Js) := by
  intro k m
  obtain ⟨xs,_,h⟩ := BookJointChoice.bind_mem.mp m
  obtain ⟨q,e,rfl⟩ := List.mem_map.mp h
  exact ⟨(⟨(At) xs,rfl⟩,(q,())),(Bool.and_eq_true ..).mp (List.mem_filter.mp e).2 |>.1,rfl⟩

def represented :=
  ∀ q ∈ roots3, ∀ xs, ∃ ys ∈ hs, (F).facts (index R (q,())) xs = (F).facts (index R (q,())) ys

theorem size105 : (Js).length = 3 * hs.length := by
  induction hs with
  | nil => rfl
  | cons x l ih =>
    simp only [batch,List.bind,List.map_cons,List.join,List.length_append,List.length_map,
      List.length_cons] at ih ⊢
    rw [ih,three]
    simp;omega

end Obligations.Audit.BookOptionCover
