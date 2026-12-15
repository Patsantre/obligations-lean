import Audit.BookOptionCoverStatic
import Audit.ParagraphReview
import Audit.BookBasisKeys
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

open ParagraphReview
noncomputable def row (w : Worlds) (q : Paragraph) : Sheet V :=
  match BookGround.pick R P (Mark) r w B₀ (index R (q,())) with
  | some x => (P).write (q,()) x
  | none => fun _ => none
local notation "Row" => row p out a b other cut day amount terms r s
noncomputable def sheets105 (w : Worlds) := paragraphs.map ((Row) w)
local notation "Rows" => sheets105 p out a b other cut day amount terms r s

theorem entry (w : Worlds) (k : Keys) t x :
    BookGround.reports R P (Mark) r (Single) w k t x ↔
    (Mark) B₀ k = t ∧ ∃ f ∈ (Rows) w, f k = some x := by
  constructor
  · rintro ⟨z,rfl,e,⟨q,⟨⟩⟩,_,y,hy,h⟩
    exact ⟨e,_,List.mem_map_of_mem _ (ParagraphReview.covers q),by unfold row; rw [hy];exact h⟩
  rintro ⟨e,f,m,h⟩
  obtain ⟨q,_,rfl⟩ := List.mem_map.mp m
  refine ⟨B₀,rfl,e,(q,()),BookFill.active p out a b other cut day amount terms s q _,?_⟩
  unfold row at h
  cases hy : BookGround.pick R P (Mark) r w B₀ (index R (q,())) with
  | none => rw [hy] at h; cases h
  | some y => rw [hy] at h; exact ⟨y,rfl,h⟩

theorem table105 (w : Worlds) :
    BookBasis.coherent ((Rows) w) ↔ ¬BookLocalGlobal.collision R P (Mark) r (Single) w := by
  simp only [BookLocalGlobal.collision,entry p out a b other cut day amount terms r s]
  constructor
  · rintro ok ⟨k,_,x,y,⟨_,f,m,h⟩,⟨_,g,n,j⟩,ne⟩
    exact ok f m g n k ⟨x,y,h,j,ne⟩
  rintro no f m g n k ⟨x,y,h,j,ne⟩
  exact no ⟨k,_,x,y,⟨rfl,f,m,h⟩,⟨rfl,g,n,j⟩,ne⟩

end Obligations.Audit.BookOptionCover
