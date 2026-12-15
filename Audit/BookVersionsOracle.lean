import Audit.BookVersionsRevisionRun
namespace Obligations.Audit.BookFill.Versions
open Consistency Composition BookReadings BookChronology Identity Documents
open ParagraphFields BookPropagation
variable {P I : Type} [DecidableEq P] {r : Profile}

open Origin Sales.Timed Paragraphs ParagraphSources BookSuretyPayment

def everywhere (_ _ : I) (_ : Topic) := True
variable (ds : I → Identity.Case String P r)
local notation "B" => expanded ds
local notation "M" => family ds everywhere
local notation "Plans" => fun i => planOf (expanded ds i)


def point : Assessment (Version I P → Lawsuits String P) Profile :=
  ⟨Prod.snd,⟨0,0⟩,⟨0,0⟩,r⟩

private theorem unique_nonfixed (q : Paragraph) (h : LocalVariants.fixed (leader q) ≠ true) :
    leader q = q := by
  rcases split_rows q with f | rfl | ⟨k,rfl⟩
  · exact (h f).elim
  · rfl
  cases k <;> rfl

variable (y : Portfolio.Answers (fun i => planOf (expanded ds i)))

theorem agree_questions (w : Witness M (point (I := I) (P := P) (r := r)) y)
    (i j : Version I P) (q t : Paragraph)
    (eq : query ((B) i) i.2 q = query ((B) j) j.2 t) :
    reply ((B) i) (y i) q = reply ((B) j) (y j) t := by
  have e : leader q = leader t := congrArg Question.q eq
  by_cases f : LocalVariants.fixed (leader q) = true
  · rw [w.1.1.2 i q f,w.1.1.2 j t (e ▸ f)]
    exact congrArg Identity.answer eq
  have a := unique_nonfixed q f
  have b := unique_nonfixed t (by rwa [← e])
  have same := a.symm.trans (e.trans b)
  subst t
  exact w.1.2 i j q (fun _ _ => trivial) eq

end Obligations.Audit.BookFill.Versions
