import Audit.BookCoupledLimit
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

def permits (o : Full V) (j : Slot R)
    (u : Assessment (localAt R F j).History (localAt R F j).Reading)
    (x : Answer R F j) (n : Nat) :=
  Witness (localAt R F j).model u x ∧
  extendsReport (setSurviving o n) (((W).source j).report x)

local notation "Rule" => permits p out a b other cut day amount terms s

theorem report_rigid (o : Full V) : rigid ((Rule) o) := by
  intro j u x l h f g ne n
  refine ⟨f.1,?_⟩
  rintro (k|k) v hit
  · cases k <;> first | exact f.2 _ _ hit | skip
    have e : some l = some h := (f.2 _ _ hit).trans (g.2 _ _ hit).symm
    exact False.elim (ne (Option.some.inj e))
  exact f.2 _ _ hit

theorem cap105 (o : Full V) (xs : Hist) (n : Nat)
    (h : accepts (Inputs) ((Rule) o) xs n) : n ≤ amount := by
  obtain ⟨x,w,g⟩ := h U
  change Nat at x
  have e : some n = some x := g (.inl .surviving) _ rfl
  have z := (BookChronology.range cut day amount (summaryOf out cut day xs) x).mp w
  rw [Option.some.inj e]
  exact Nat.le_trans z.2 (Nat.min_le_left ..)

theorem common105 (o : Full V) (xs : Hist) (n : Nat) :
    accepts (Inputs) ((Rule) o) xs n ↔ common R F ((AtD) xs) (setSurviving o n) := by
  constructor
  · intro h j _
    obtain ⟨x,w,g⟩ := h j
    refine ⟨x,w,?_⟩
    rintro i rfl _
    exact g
  intro h j
  obtain ⟨x,w,g⟩ := h j (every_slot p out a b other cut day amount terms r s xs j)
  obtain ⟨_,i,e⟩ := j
  subst_vars
  exact ⟨x,w,g i rfl (BookFill.active p out a b other cut day amount terms s i.1 _)⟩

end Obligations.Audit.BookCoupled
