import Audit.BookCoupledArchive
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

open BookBasis
local notation "Rows" => Paragraph → List (Report (Keys) (Value V))

def visible (rs : Rows) (k : Keys) :=
  ∃ row ∈ table rs, ∀ f ∈ row, ∃ u, f k = some u

def coversShared (rs : Rows) (base : Full V) :=
  ∀ (xs : Hist) (j : Slot R) (x : Answer R F j),
    Witness (localAt R F j).model ((Inputs) j xs) x →
    ∀ k v, ((W).source j).report x k = some v → k ≠ .inl .surviving →
    visible rs k ∨ base k = v

theorem from_table (rs : Rows) (eqV : Equality V) (ks : List (Keys))
    (enough : covered rs ks) (base o : Full V) (gs : List (Report (Keys) (Value V)))
    (hit : gs ∈ @search _ _ eqV.test ks (table rs)) (ext : ∀ f ∈ gs, extendsReport o f)
    (k : Keys) :
    (visible rs k → combineRows gs base k = o k) ∧
    (¬visible rs k → combineRows gs base k = base k ∨ combineRows gs base k = o k) := by
  obtain ⟨take,sub,ok⟩ := (@BookBasis.sound _ _ eqV.test ks _ enough (table rs)
    (fun z g _ e => BookJointChoice.bind_mem.mpr ⟨z,g,e⟩) gs hit)
  constructor
  · rintro ⟨row,m,a₀⟩
    obtain ⟨f,b₀,c⟩ := take row m
    obtain ⟨u,e⟩ := a₀ f b₀
    exact (merged gs base ok f c k u e).trans (ext _ c _ _ e).symm
  intro _
  clear take sub ok hit
  induction gs with
  | nil => exact .inl rfl
  | cons f gs ih =>
    change (f k).getD (combineRows gs base k) = _ ∨ (f k).getD (combineRows gs base k) = _
    cases e : f k with
    | none => exact ih (fun g m => ext g (.tail _ m))
    | some v => exact .inr (ext f (.head _) k v e).symm

end Obligations.Audit.BookCoupled
