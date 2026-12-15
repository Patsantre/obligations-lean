import Audit.BookOptionCoverArchive
import Audit.BookEffectiveExtend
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


local notation "Single" => fun z => z = B₀
local notation "Short" => fun init : Worlds => @expand _ _ (Classical.typeDecidableEq _)
  ((Options) init) (BookLocalGlobal.selectLocal R P init) (Groups)

theorem static105 (initial : Worlds) (v : Val) (fixed : staticRows s) :
    C ↔ ∃ u ∈ (Short) initial, ¬BookLocalGlobal.collision R P (Mark) r (Single) u := by
  obtain ⟨rep,silent⟩ := ordinary p out a b other cut day amount terms s fixed
  constructor
  · intro cert
    obtain ⟨u,m,no⟩ := (search105 p out a b other cut day amount terms r s [[]] initial v rep silent).mp cert
    refine ⟨u,m,?_⟩
    rintro ⟨k,t,x,y,⟨z,rfl,tb,i,on,l,e,h⟩,⟨c,rfl,tc,j,act,n,f,d⟩,ne⟩
    exact no ⟨k,t,x,y,⟨B₀,rfl,tb,i,on,l,e,h⟩,⟨B₀,rfl,tc,j,act,n,f,d⟩,ne⟩
  rintro ⟨u,m,no⟩
  have ok := good R P (Mark) r (Scope) initial (Groups) v
    (proper105 p out a b other cut day amount terms r s [[]]) u m
  have g := BookLocalGlobal.publishable R P (Mark) r (Single) u
    (by rintro z rfl; exact ok _ rfl) no
  apply (BookGround.exact R P (Mark) r (Scope) ⟨B₀,rfl⟩
    (active105 p out a b other cut day amount terms s)).mpr
  refine ⟨v,_,BookEffective.extend p out a b other cut day amount terms r s fixed _
    (g B₀ rfl) (fun d => min d.collectible d.lower) ?_⟩
  intro xs
  exact (BookChronology.range cut day amount _ _).mp
    (endpoints cut day amount _ (summary_ok out cut day xs).2).1

end Obligations.Audit.BookOptionCover
