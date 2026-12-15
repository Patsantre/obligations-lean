import Audit.BookSettledProjection
namespace Obligations.Audit.BookSettled
open Paragraphs
def applies (sold : Bool) (p : Paragraph) : Bool :=
  match p with
  | ⟨.succession,i⟩ => decide (i.val = 5 ∨ i.val = 15 ∨ (sold = true ∧ i.val ≤ 10))
  | _ => true

def keep (sold : Bool) (i : Paragraph × Unit) := applies sold i.1

theorem counts :
    (ParagraphReview.paragraphs.filter (applies true)).length = 101 ∧
    (ParagraphReview.paragraphs.filter (applies false)).length = 91 := ⟨rfl,rfl⟩
end Obligations.Audit.BookSettled
