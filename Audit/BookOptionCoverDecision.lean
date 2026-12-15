import Audit.BookOptionCoverRows
import Audit.BookBasisRaw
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

local notation "Rows" => sheets105 p out a b other cut day amount terms r s
def test {K : Type} {Y : K → Type} [∀ k, DecidableEq (Y k)] (ks : List K)
    (tables : List (List (Report K Y))) := tables.any (BookBasis.check ks)

theorem decide105 (initial : Worlds) (v : Val) (fixed : staticRows s)
    (eqV : BookBasis.Equality V) (ks : List (Keys))
    (enough : ∀ w ∈ (Short) initial, BookBasis.detects ((Rows) w) ks) :
    C ↔ @test _ _ eqV.test ks (((Short) initial).map (Rows)) = true := by
  have e := static105 p out a b other cut day amount terms r s initial v fixed
  refine e.trans ?_
  unfold test
  rw [List.any_eq_true]
  constructor
  · rintro ⟨w,m,no⟩
    exact ⟨_,List.mem_map_of_mem _ m,(@BookBasis.checked _ _ eqV.test ks ((Rows) w) ((Rows) w) (enough w m) (fun _ h => h)).mpr
      ((table105 p out a b other cut day amount terms r s w).mpr no)⟩
  rintro ⟨xs,h,ok⟩
  obtain ⟨w,m,rfl⟩ := List.mem_map.mp h
  exact ⟨w,m,(table105 p out a b other cut day amount terms r s w).mp
    ((@BookBasis.checked _ _ eqV.test ks ((Rows) w) ((Rows) w) (enough w m) (fun _ t => t)).mp ok)⟩

theorem fields105 (initial : Worlds) :
    ∃ ks, ∀ w ∈ (Short) initial, BookBasis.detects ((Rows) w) ks := by
  obtain ⟨ks,_,hit⟩ := BookBasis.finiteKeys (((Short) initial).bind (Rows))
  exact ⟨ks,fun w m f x g y => hit f (BookJointChoice.bind_mem.mpr ⟨w,m,x⟩)
    g (BookJointChoice.bind_mem.mpr ⟨w,m,y⟩)⟩

end Obligations.Audit.BookOptionCover
