import Audit.BookAfterCut
namespace Obligations.Audit.BookAfterCutTransfer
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
open BookEffective (patch extend read_patch other_patch suit_patch baseCommon)
local notation "Here" => fun w xs => ∀ i, answers R P (Mark) r ((At) xs) i w
local notation "One" => fun w xs j => ∃ x, (Sheet) w xs (.inr j) = some x ∧
  Witness (localAt R F j).model ((Inputs) j xs) x ∧
  extendsReport ((Read) w xs) (((W).source j).report x)


open BookInside
variable {I : Type} (next : I → PostedPayments Id Party) (days caps : I → Nat)
theorem transferAll (ord : b ≤ a) (fixed : staticRows s) (f : FilingBounds → Nat)
    (test : Full V → Prop)
    (proof : ∀ xs o, allFit terms xs r s o → test o)
    (old : BookAuthorArchive.unified p out a b other cut day amount terms r s
      (fun xs n => f ((Sig) xs) = n) test)
    (same : ∀ i, (next i).file.journal = out.file.journal) :
    ∃ data picks, ∀ g, BookAfterCut.total g → ∀ i, certified p (next i) a b other cut (days i) (caps i) terms r s data picks g test := by
  obtain ⟨valid,w,h,_⟩ := old
  obtain ⟨last,data,picks,init⟩ := chooseBase p out a b other cut day amount terms r s ord w (h _ rfl)
  refine ⟨data,picks,?_⟩
  intro g total i
  have sameLast : matchesLast p (next i) b := by
    unfold matchesLast
    rw [same i]
    exact last
  apply strengthen _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ proof
  apply synchronize _ _ _ _ _ _ _ _ _ _ _ _ _ ord sameLast fixed init
  · intro u hu
    rw [show u = stamp cut (days i) u.history from hu]
    apply (valid_whole _ _ _ _ _ _ _ _ _ _ _ ord).mpr
    apply (ready_iff ..).mpr
    apply (ready_iff p out a b other cut day amount terms u.history r s).mp
    exact (valid_whole _ _ _ _ _ _ _ _ _ _ _ ord).mp (valid _ rfl)
  intro xs
  let d := (docket (next i) cut (days i) (caps i) xs).history
  apply total d
  exact ((BookChronology.range cut (days i) (caps i) _ _).mp
    (endpoints cut (days i) (caps i) _ (summary_ok (next i) cut (days i) xs).2).1).2

theorem transfer (ord : b ≤ a) (fixed : staticRows s) (f : FilingBounds → Nat)
    (total : BookAfterCut.total f) (test : Full V → Prop)
    (proof : ∀ xs o, allFit terms xs r s o → test o)
    (old : BookAuthorArchive.unified p out a b other cut day amount terms r s
      (fun xs n => f ((Sig) xs) = n) test)
    (same : ∀ i, (next i).file.journal = out.file.journal) :
    ∃ data picks, ∀ i, certified p (next i) a b other cut (days i) (caps i) terms r s data picks f test := by
  obtain ⟨data,picks,all⟩ := transferAll p out a b other cut day amount terms r s next days caps
    ord fixed f test proof old same
  exact ⟨data,picks,all f total⟩

end Obligations.Audit.BookAfterCutTransfer
