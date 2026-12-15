import Audit.BookAuthorArchiveModel
namespace Obligations.Audit.BookAuthorArchive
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

theorem fromWorld (w : Worlds) (ok : (OK) w) (xs : Hist) :
    allFit terms xs r s ((Read) w xs) := by
  have ready : common R F ((AtD) xs) ((Read) w xs) := by
    intro j _
    obtain ⟨x,_,v,e⟩ := BookEffective.oneSlot p out a b other cut day amount terms r s w xs
      (ok ((At) xs) rfl) j
    refine ⟨x,v,?_⟩
    intro i eq _
    subst j
    exact e
  have acc := (BookColumns.joint R W ((At) xs) r _).mp ready
  exact (fits_iff p out a b other cut day amount terms xs r s _).mp
    ((whole_exact p out a b other cut day amount D xs r _).mp acc).2

variable {need : Paragraph → Prop} {o : Full V} {t : Terms} {ys : Lawsuits Id Party} {pr : Profile}

theorem tailOne {k : Paragraph} {i : Item Id Party V k}
    {tail : Supply Id Party V (exceptFor need k)}
    (h : allFit t ys pr (add k i tail) o) : allFit t ys pr tail o := by
  intro n hn root
  simpa only [add,dif_neg hn.2] using h n hn.1 root

theorem tailGroup {I : Type} {root : I → Paragraph}
    {items : ∀ k, Item Id Party V (root k)}
    {tail : Supply Id Party V (outside need root)}
    (h : allFit t ys pr (insertGroup root items tail) o) : allFit t ys pr tail o := by
  intro n hn mem
  simpa only [insertGroup,dif_neg hn.2] using h n hn.1 mem

end Obligations.Audit.BookAuthorArchive
