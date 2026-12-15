import Audit.BookFillFinal
namespace Obligations.Audit.BookFill
open Consistency Composition Paragraphs ParagraphSources RegistryIdentity BookReadings
open Surety (Moment)
open BookExit hiding t
variable {P : Type} [DecidableEq P]
variable (f : Finale P) (t : BookReadings.Terms) (r : Profile)
local notation "A" => f.account
local notation "N" => f.notice
local notation "B" => f.book
local notation "D" => f.date
local notation "V" => f.provider
local notation "E" => f.vote

def FinalValue : FinalKey → Type
  | .posting => Nat
  | .novation => {s : Novation.Security P // s.provider ≠ f.account.key.debtor} →
      Except (Damages.Issue String) Bool
  | i => (finalCell P i).Outcome

def finalView : (i : FinalKey) → (finalCell P i).Outcome → FinalValue f i
  | .posting, x => x.applied f.notice.id
  | .novation, x => fun s => x s.val
  | .support, x => x
  | .thing, x => x
  | .risk, x => x
  | .accord, x => x
  | .bar, x => x
  | .assigned, x => x
  | .title, x => x
  | .release, x => x
  | .endings, x => x

abbrev FinalSheet := (i : FinalKey) → FinalValue f i
def finalReport (x : FinalAnswers P) : FinalSheet f := fun i => finalView f i (x i)

theorem final_exists (valid : finalValid f t r) : ∃ x, finalSolved f t r x := by
  have each (i : FinalKey) := (finalCell P i).registered.realizable (entry (finalRoot i)).proved
    (finalRequest f t r i) (valid i)
  exact ⟨fun i => Classical.choose (each i),fun i => Classical.choose_spec (each i)⟩

theorem final_same (valid : finalValid f t r) (i : FinalKey)
    {x y : (finalCell P i).Outcome}
    (a : Witness (finalCell P i).model (finalRequest f t r i) x)
    (b : Witness (finalCell P i).model (finalRequest f t r i) y) :
    finalView f i x = finalView f i y := by
  have ordinary (h : LocalVariants.restricted (finalRoot i) = false) : x = y := by
    have fixed := afterBank_fixed _ ((bankRemaining_exact _).mp
      (show bankRemaining (finalRoot i) = true by cases i <;> rfl))
    have same := LocalVariants.fixed_same _ fixed _ _ _ _ (valid i) a b
    simpa [LocalVariants.same,h] using same
  cases i <;> try exact congrArg _ (ordinary rfl)
  · obtain ⟨z,run⟩ := valid .posting
    have v : 2 * z.applied f.notice.id = 2 * x.applied f.notice.id :=
      a.2 .entries f.notice.id _ ⟨.head _,z,run,rfl⟩
    have w : 2 * z.applied f.notice.id = 2 * y.applied f.notice.id :=
      b.2 .entries f.notice.id _ ⟨.head _,z,run,rfl⟩
    change x.applied f.notice.id = y.applied f.notice.id
    omega
  · funext s
    exact (a.1 s.val s.property).trans (b.1 s.val s.property).symm

theorem final_unique (valid : finalValid f t r) (x y : FinalAnswers P)
    (hx : finalSolved f t r x) (hy : finalSolved f t r y) :
    finalReport f x = finalReport f y := funext fun i => final_same f t r valid i (hx i) (hy i)

end Obligations.Audit.BookFill
