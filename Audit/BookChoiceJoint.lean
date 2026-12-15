import Audit.BookChoiceRange
namespace Obligations.Audit.BookFill.Events
open Consistency Composition BookReadings BookChronology Identity
open Surety Security
variable {Id P I : Type} [DecidableEq Id] [DecidableEq P] {r : Profile}
open Origin Documents
open IndependentGuarantee.GuarantorLiability (Interest)
open IndependentGuarantee.BeneficiaryLiability (Shares)

structure Trial (a : Archive P) (r : Profile) where
  q : BookSanctions.Case String P
  valid : BookSanctions.valid q
  compile : ∀ x, BookSanctions.allowed q x → Source P r
  court : ∀ x h, (compile x h).court = q
  value : ∀ x h, (compile x h).penalty = x
  origin : ∀ x h, FromArchive a (compile x h)

variable {a : Archive P} (ds : I → Trial a r)
abbrev Policy (P : Type) := CourtId P → Option Nat

noncomputable def applyPolicy (f : Policy P) (i : I) :=
  let d := ds i
  d.compile _ (selection d.q d.valid (f (courtId d.q))).1

theorem selected (f : Policy P) (i : I) :
    (applyPolicy ds f i).penalty =
      decideAmount (applyPolicy ds f i).court (f (courtKey (applyPolicy ds f i))) := by
  unfold courtKey applyPolicy
  dsimp only
  rw [(ds i).value,(ds i).court]
  rfl

theorem all_choices (f : Policy P) : joint (applyPolicy ds f) := by
  have read (i) : FromArchive a (applyPolicy ds f i) := (ds i).origin _ _
  apply (archive_exact _ _ read).mpr
  intro i j key _
  have id : courtKey (applyPolicy ds f i) = courtKey (applyPolicy ds f j) := key.1
  rw [selected ds f i,selected ds f j,id,same_court a _ read i j id]

theorem exact_at (i : I) (x : Option Nat) :
    (∃ f, joint (applyPolicy ds f) ∧ (applyPolicy ds f i).penalty = x) ↔
      BookSanctions.allowed (ds i).q x := by
  constructor
  · rintro ⟨f,_,eq⟩
    rw [← eq,← (ds i).court _ (selection _ (ds i).valid (f (courtId (ds i).q))).1]
    exact (applyPolicy ds f i).allowed
  intro ok
  refine ⟨fun _ => x,all_choices ds _,?_⟩
  exact ((ds i).value _ (selection _ (ds i).valid x).1).trans ((selection _ (ds i).valid x).2 ok)

end Obligations.Audit.BookFill.Events
