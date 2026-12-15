import Audit.BookEffectiveExtend
import Audit.BookEffectiveTable
namespace Obligations.Audit.BookEffective
open BookFill BookCoupled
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

local notation "Rule" => BookCoupled.permits p out a b other cut day amount terms s
set_option quotPrecheck false
local notation "Valid" => (∀ u, BookChronology.histories cut day u → validAt R P u r)
local notation "Archive" => BookBasis.archive p out a b other cut day amount terms r s
local notation "Worlds" => World R P (Option SuretyConsistency.FilingBounds)

local notation "Read" => BookCoupled.read p out a b other cut day amount terms r s
local notation "Scope" => @BookChronology.histories Id Party cut day
local notation "Sheet" => fun w xs => atHistory R P (Mark) r ((At) xs) w
local notation "OK" => fun w => ∀ u, (Scope) u → ∀ i, answers R P (Mark) r u i w
local notation "Pairs" => (Keys) × Option SuretyConsistency.FilingBounds

open SuretyConsistency (FilingBounds)
local notation "Here" => fun w xs => ∀ i, answers R P (Mark) r ((At) xs) i w
local notation "One" => fun w xs j => ∃ x, (Sheet) w xs (.inr j) = some x ∧
  Witness (localAt R F j).model ((Inputs) j xs) x ∧
  extendsReport ((Read) w xs) (((W).source j).report x)

def value (w : Worlds) (d : FilingBounds) : Nat :=
  (show Option Nat from w ⟨.inl (.inl .surviving),some d⟩).getD 0

theorem recorded (xs : Hist) (w : Worlds) (h : (Here) w xs) :
    let n := value p out a b other cut day amount terms s w ((Sig) xs)
    (Read) w xs (.inl .surviving) = some n ∧ legal ((Sig) xs) n := by
  obtain ⟨x,_,v,e⟩ := oneSlot p out a b other cut day amount terms r s w xs h U
  have hit : (Read) w xs (.inl .surviving) = some (show Nat from x) :=
    e (.inl .surviving) _ rfl
  have eq : value p out a b other cut day amount terms s w ((Sig) xs) = (show Nat from x) :=
    congrArg (fun y : Option Nat => y.getD 0) hit
  dsimp only
  rw [eq]
  exact ⟨hit,(BookChronology.range cut day amount (summaryOf out cut day xs) _).mp v⟩

theorem complete (ord : b ≤ a) (fixed : staticRows s) (w : Worlds)
    (ready : validAt R P B₀ r) (h : (Here) w []) (ts : Requests) (pass : check ts = true) :
    (Valid) ∧ (OK) (patch p out a b other cut day amount terms r s w (assign ts)) := by
  have good := (BookBasis.anchor105 p out a b other cut day amount terms r s ord fixed []).mpr
    ⟨ready,_,baseCommon p out a b other cut day amount terms r s w h⟩
  refine ⟨good.1,extend p out a b other cut day amount terms r s fixed w h _ ?_⟩
  intro xs
  rcases found ts ((Sig) xs) with mem | eq
  · exact ((check_iff ts).mp pass _ mem).1
  rw [eq]
  exact (BookChronology.range cut day amount _ _).mp
    (endpoints cut day amount _ (summary_ok out cut day xs).2).1

theorem feasible (ts : Requests) (f : FilingBounds → Nat)
    (h : ∀ t ∈ ts, legal t.1 t.2 ∧ f t.1 = t.2) : check ts = true :=
  (check_iff ts).mpr (fun t ht =>
    ⟨(h t ht).1,recover ts f (fun u hu => (h u hu).2) t ht⟩)

end Obligations.Audit.BookEffective
