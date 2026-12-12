import Audit.ChoiceLossOrder
import Audit.ParagraphFields

namespace Obligations.Audit.ChoiceOrderFields
open ChoiceTiming ChoiceLossBook ChoiceLossOrder ParagraphFields Paragraphs

inductive Field where | order | selected | loss
  deriving DecidableEq

def Value (m n : Nat) : Field → Type
  | .order => List (Mark m n)
  | .selected => Option Bool
  | .loss => Sum (Damages.Issue String) ChoiceLossBook.Outcome

private instance (m n) (k : Field) : DecidableEq (Value m n k) := by
  cases k <;> unfold Value <;> infer_instance

private def recordLoss : Except (Damages.Issue String) ChoiceLossBook.Outcome → Value m n .loss
  | .ok x => .inr x
  | .error e => .inl e

private def choiceRow (order : List (Mark m n)) (choice : Option Bool) : Report Field (Value m n)
  | .order => some order
  | .selected => some choice
  | .loss => none

private def lossRow (order : List (Mark m n)) (loss : Value m n .loss) : Report Field (Value m n)
  | .order => some order
  | .selected => none
  | .loss => some loss

structure Hearing (P : Type) where
  caseFile : Case P
  prior : List (Event Bool)
  left : List (SameDay caseFile.loss.when.day)
  right : List (SameDay caseFile.loss.when.day)
  seen : Surety.Moment
  reading : Reading

namespace Hearing
variable (h : Hearing P)
abbrev Order := List (Mark h.left.length h.right.length)
abbrev Constraints := Links h.left.length h.right.length
abbrev Fields := Value h.left.length h.right.length

def selected (order : h.Order) :=
  (selection h.caseFile (h.prior ++ earlierEvents h.left h.right order)).map (·.selected)

def loss [DecidableEq P] (order : h.Order) : h.Fields .loss :=
  recordLoss (read h.caseFile (h.prior ++ earlierEvents h.left h.right order) h.seen h.reading)

def rows [DecidableEq P] (choiceLinks lossLinks : h.Constraints) : Paragraph → List (Report Field h.Fields)
  | ⟨.notion,⟨3,_⟩⟩ => (orders choiceLinks).map (fun order => choiceRow order (h.selected order))
  | ⟨.termination,⟨9,_⟩⟩ => (orders lossLinks).map (fun order => lossRow order (h.loss order))
  | _ => [fun _ => none]

def merged [DecidableEq P] (choiceLinks lossLinks : h.Constraints) :=
  choices [.order,.selected,.loss] (h.rows choiceLinks lossLinks) ParagraphReview.paragraphs (fun _ => none)

theorem merged_exact [DecidableEq P] (choiceLinks lossLinks : h.Constraints) (o : ParagraphFields.Outcome Field h.Fields) :
    (∃ row ∈ h.merged choiceLinks lossLinks, extendsReport o row) ↔
      Admissible choiceLinks (o .order) ∧ Admissible lossLinks (o .order) ∧
      o .selected = h.selected (o .order) ∧ o .loss = h.loss (o .order) := by
  unfold merged
  rw [choices_exact _ (by intro k; cases k <;> simp [List.mem_cons])]
  constructor
  · rintro ⟨_,all⟩
    obtain ⟨r,rr,one⟩ := all ⟨.notion,3⟩ (ParagraphReview.covers _)
    obtain ⟨s,ss,two⟩ := all ⟨.termination,9⟩ (ParagraphReview.covers _)
    obtain ⟨i,hi,rfl⟩ := List.mem_map.mp rr
    obtain ⟨j,hj,rfl⟩ := List.mem_map.mp ss
    have oi := one Field.order i rfl
    have oj := two Field.order j rfl
    subst i; subst j
    exact ⟨(orders_exact ..).mp hi,(orders_exact ..).mp hj,one .selected _ rfl,two .loss _ rfl⟩
  · rintro ⟨first,second,sel,out⟩
    refine ⟨by simp [extendsReport],fun p _ => ?_⟩
    unfold rows
    split
    · refine ⟨_,List.mem_map.mpr ⟨o .order,(orders_exact ..).mpr first,rfl⟩,?_⟩
      intro k v hv
      cases k <;> simp [choiceRow] at hv <;> cases hv <;> first | rfl | exact sel
    · refine ⟨_,List.mem_map.mpr ⟨o .order,(orders_exact ..).mpr second,rfl⟩,?_⟩
      intro k v hv
      cases k <;> simp [lossRow] at hv <;> cases hv <;> first | rfl | exact out
    · exact ⟨_,.head _,by simp [extendsReport]⟩

def outcomeAt [DecidableEq P] (order : h.Order) : ParagraphFields.Outcome Field h.Fields
  | .order => order
  | .selected => h.selected order
  | .loss => h.loss order

theorem joint_chronology [DecidableEq P] (a b : h.Constraints) :
    (∃ o row, row ∈ h.merged a b ∧ extendsReport o row) ↔
      ∃ order, Admissible (a ++ b) order := by
  constructor
  · rintro ⟨o,row,member,ext⟩
    obtain ⟨one,two,_,_⟩ := (h.merged_exact a b o).mp ⟨row,member,ext⟩
    refine ⟨o .order,one.1,fun edge mem => ?_⟩
    rcases (ChoiceLossBook.mem_append edge a b).mp mem with left | right
    · exact one.2 edge left
    · exact two.2 edge right
  · rintro ⟨order,sequence,precedence⟩
    let o := h.outcomeAt order
    obtain ⟨row,member,ext⟩ := (h.merged_exact a b o).mpr
      ⟨⟨sequence,fun e he => precedence e (List.mem_append_of_mem_left _ he)⟩,
       ⟨sequence,fun e he => precedence e (List.mem_append_of_mem_right _ he)⟩,rfl,rfl⟩
    exact ⟨o,row,member,ext⟩

theorem fixed_witness [DecidableEq P] (a b : h.Constraints) (o : ParagraphFields.Outcome Field h.Fields)
    (member : ∃ row ∈ h.merged a b, extendsReport o row)
    (clock : h.seen.before h.caseFile.loss.when = false) (choice : o .selected = some v) :
    ∃ e : Election (agreement h.caseFile.holder),
      selection h.caseFile (h.prior ++ earlierEvents h.left h.right (o .order)) = some e ∧
      Consistency.Composition.Witness (ChoiceConsistency.alternative Bool)
        ⟨⟨agreement h.caseFile.holder,e.priorStage,e.initiative,e.selected⟩,h.caseFile.loss.when,h.seen,()⟩
        (some v) := by
  obtain ⟨_,_,sel,_⟩ := (h.merged_exact a b o).mp member
  rw [sel] at choice
  unfold selected at choice
  cases eq : selection h.caseFile (h.prior ++ earlierEvents h.left h.right (o .order)) with
  | none => simp [eq] at choice
  | some e =>
    simp [eq] at choice
    exact ⟨e,rfl,choice ▸ selection_witness _ _ _ clock _ eq⟩

end Hearing
private def notice (choice : Bool) : SameDay paintingCase.loss.when.day :=
  ⟨⟨.notice .debtor (.received 15),choice⟩,rfl⟩

private def sample : Hearing String := ⟨paintingCase,[],[notice false],[notice true],⟨16,0⟩,.fixedSubjectOnly⟩
private def left : Mark 1 1 := some (.inl 0)
private def right : Mark 1 1 := some (.inr 0)

private def outcomes (h : Hearing String) (a b : h.Constraints) :=
  ((h.merged a b).map (fun row => (row .selected,row .loss))).eraseDups

#guard (outcomes sample [] []).length == 3
#guard outcomes sample [(left,right)] [(left,none)] ==
  [(some (some false),some (.inr (.affected .extinguished 0)))]
#guard !(sample.merged [(left,none)] []).isEmpty
#guard !(sample.merged [] [(none,left)]).isEmpty
#guard (sample.merged [(left,none)] [(none,left)]).isEmpty
#guard outcomes sample [(none,left)] [(none,right)] == [(some none,some (.inr .openBeforeChoice))]
private def later := {sample with reading := .plenum54}
#guard outcomes later [(none,left)] [(none,right)] == [(some none,some (.inr (.beforeChoice .remainingPerformance)))]

private def unproved : Hearing String :=
  {sample with caseFile := {paintingCase with loss := {paintingCase.loss with occurred := .pending}}}

#guard outcomes unproved [(left,right)] [(left,none)] ==
  [(some (some false),some (.inl (.factNeeded paintingCase.loss.id)))]

end Obligations.Audit.ChoiceOrderFields
