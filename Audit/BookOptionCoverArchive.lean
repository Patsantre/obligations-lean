import Audit.BookOptionCoverDynamic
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
local notation "C" => BookGround.certified R P (Mark) r (Scope)
local notation "Groups" => (batch p out a b other cut day amount terms r s [[]])
local notation "Options" => menu R P
local notation "Candidates" => fun init : Worlds => @expand _ _ (Classical.typeDecidableEq _)
  ((Options) init) (BookLocalGlobal.selectLocal R P init) (Js)

theorem ordinary (fixed : staticRows s) :
    represented p out a b other cut day amount terms s [[]] ∧ Quiet := by
  constructor
  · intro q m xs
    have ne : q ≠ paragraph Tag.suit := by
      intro eq
      subst q
      rw [three] at m
      simp [paragraph] at m
      rcases m with m|m|m <;> cases m
    exact ⟨[],.head _,(source_stable p out a b other cut day amount terms s fixed _
      (distinctSuit p cut day terms s q ne)).1 xs []⟩
  intro q ne x
  exact (source_stable p out a b other cut day amount terms s fixed _
    (distinctSuit p cut day terms s q ne)).2 x

theorem search105 (initial : Worlds) (v : Val) (cover : Rep) (silent : Quiet) :
    C ↔ ∃ u ∈ (Candidates) initial, ¬BookLocalGlobal.collision R P (Mark) r (Scope) u := by
  have on := active105 p out a b other cut day amount terms s
  have law := shield105 p out a b other cut day amount terms r s hs cover silent
  have shape := proper105 p out a b other cut day amount terms r s hs
  rw [BookGround.exact R P (Mark) r (Scope) ⟨B₀,rfl⟩ on]
  constructor
  · rintro ⟨_,w,h⟩
    obtain ⟨u,m,g⟩ := relevantProjection R P (Mark) r (Scope) initial (Js) v on w
    refine ⟨u,m,fun bad => ?_⟩
    have ok := good R P (Mark) r (Scope) initial (Js) v shape u m
    obtain ⟨i,j,no⟩ := prohibit _ _ _ _ _ (Js) v law u ok bad
    have hit (q : Req) : matchesKey R P w (token R P (Mark) r (Scope) (Js) u q) := by
      unfold token
      split
      · rename_i rel
        unfold mark
        split
        · rename_i f
          exact ((g q rel (h _ q.1.property q.2)).2 f).symm
        trivial
      trivial
    exact no w (hit i) (hit j) (h _ i.1.property i.2) (h _ j.1.property j.2)
  rintro ⟨u,m,no⟩
  exact ⟨v,_,BookLocalGlobal.publishable R P (Mark) r (Scope) u
    (good R P (Mark) r (Scope) initial (Js) v shape u m) no⟩

end Obligations.Audit.BookOptionCover
