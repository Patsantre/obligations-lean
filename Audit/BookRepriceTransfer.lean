import Audit.BookAfterCutTransfer
import Audit.BookLifeReview
namespace Obligations.Audit.BookReprice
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
set_option maxHeartbeats 3000000
set_option maxRecDepth 8192
local notation "P" => BookColumns.plan R W
local notation "B₀" => stamp cut day ([] : Lawsuits Id Party)
local notation "Mark" => BookBasis.docketMark (X := X) out cut day amount
local notation "Hist" => Lawsuits Id Party
local notation "Sig" => fun xs : Hist => Assessment.history (docket out cut day amount xs)
local notation "Archive" => BookBasis.archive p out a b other cut day amount terms r s
local notation "Scope" => @BookChronology.histories Id Party cut day
variable {I : Type} (next : I → PostedPayments Id Party) (days caps : I → Nat)
open BookAfterCut (total)
local notation "Ground" => BookGround.certified R P (Mark) r (Scope)
local notation "RuleAt" => fun xs n => BookAfterCut.lo ((Sig) xs) = n

theorem move (ord : b ≤ a) (fixed : staticRows s)
    (old : Ground) (same : ∀ i, (next i).file.journal = out.file.journal) :
    ∃ data picks, ∀ g, total g → ∀ i, BookInside.certified p (next i) a b other cut
      (days i) (caps i) terms r s data picks g (fun _ => True) := by
  have active : ∀ u, (Scope) u → ∀ i, (P).active i u = true :=
    fun u _ i => BookFill.active p out a b other cut day amount terms s i.1 _
  have ar : Archive := (BookGround.exact R P (Mark) r (Scope) ⟨B₀,rfl⟩ active).mp old
  have live : BookEffective.realizes p out a b other cut day amount terms r s (RuleAt) := by
    apply (BookEffective.criterion _ _ _ _ _ _ _ _ _ _ _ fixed _).mpr
    refine ⟨ar,?_,?_⟩
    · rintro xs _ rfl
      exact (BookChronology.range ..).mp (endpoints cut day amount _ (summary_ok out cut day xs).2).1
    rintro xs _ ys _ rfl rfl eq
    exact congrArg BookAfterCut.lo eq
  obtain ⟨v,w,h,answers⟩ := live
  exact BookAfterCutTransfer.transferAll p out a b other cut day amount terms r s next days caps
    ord fixed BookAfterCut.lo (fun _ => True) (fun _ _ _ => trivial)
    ⟨v,w,h,answers,fun _ => trivial⟩ same

end Obligations.Audit.BookReprice
