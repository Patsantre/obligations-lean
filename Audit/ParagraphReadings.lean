import Audit.ParagraphReview

namespace Obligations.Audit.ParagraphReadings
open Consistency Paragraphs ParagraphReview

/-- Keep each interpretation attached to the outcome throughout the review. -/
def surviving (rs : List R) (xs : List O) (check : R → O → Paragraph → Option Bool) :=
  rs.bind fun r => (remaining xs (check r)).map fun o => (r,o)

def certified (rs : List R) (xs : List O) (check : R → O → Paragraph → Option Bool) :=
  rs.bind fun r => (confirmed xs (check r)).map fun o => (r,o)

theorem surviving_exact (rs : List R) (xs : List O) (check : R → O → Paragraph → Option Bool) :
    (r,o) ∈ surviving rs xs check ↔ r ∈ rs ∧ o ∈ xs ∧ ∀ p, check r o p ≠ some false := by
  simp [surviving,Composition.member_bind,List.mem_map,remaining_exact]

theorem certified_exact (rs : List R) (xs : List O) (check : R → O → Paragraph → Option Bool) :
    (r,o) ∈ certified rs xs check ↔ r ∈ rs ∧ o ∈ xs ∧ ∀ p, check r o p = some true := by
  simp [certified,Composition.member_bind,List.mem_map,confirmed,List.mem_filter,List.all_eq_true,covers]

theorem surviving_gap (rs : List R) (xs : List O) (check : R → O → Paragraph → Option Bool)
    (live : (r,o) ∈ surviving rs xs check) :
    (r,o) ∉ certified rs xs check ↔ ∃ p, p ∈ unresolved (check r) o := by
  obtain ⟨reading,mem,ok⟩ := (surviving_exact ..).mp live
  have gap := pending_iff xs (check r) o ((remaining_exact ..).mpr ⟨mem,ok⟩)
  simpa [certified_exact,confirmed,List.mem_filter,List.all_eq_true,covers,reading,mem] using gap

/-- Regression case. Two entries refer to the same alternative obligation.
Each entry alone can accept the observations under one reading of the
declaration. The observations disagree, so no reading survives jointly. -/
private def divergent (r : Bool) (_ : Unit) (p : Paragraph) :=
  let observed := match p with
    | ⟨.notion,⟨3,_⟩⟩ => false
    | _ => true
  selectionReview (some r) (some observed) p

#guard paragraphs.all (fun p => [false,true].any (fun r => divergent r () p != some false))
#guard (surviving [false,true] [()] divergent).isEmpty
#guard (surviving [false,true] [some false] (fun r => selectionReview (some r))) == [(false,some false)]
#guard (certified [false,true] [some false] (fun r => selectionReview (some r))).isEmpty

end Obligations.Audit.ParagraphReadings
