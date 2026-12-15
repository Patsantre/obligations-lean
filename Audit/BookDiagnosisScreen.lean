import Audit.BookDiagnosisTransfer
namespace Obligations.Audit.BookDiagnosis
open Paragraphs BookFill

def containsRow (g : Group) (i : Bool) :=
  g.any (fun n => Transfer.mark n == some i)

theorem mark_iff (n : Paragraph) (i : Bool) :
    Transfer.mark n = some i ↔ n = bankRoot i := by
  constructor
  · intro e
    unfold Transfer.mark at e
    split at e <;> cases e <;> rfl
  · rintro rfl
    cases i <;> rfl

theorem contains_iff (g : Group) (i : Bool) :
    containsRow g i = true ↔ bankRoot i ∈ g := by
  simp [containsRow,List.any_eq_true,mark_iff]

theorem sub_iff (g : Group) :
    Sub Bank.pair g ↔ bankRoot false ∈ g ∧ bankRoot true ∈ g := by
  constructor
  · exact fun h => ⟨h _ (.head _),h _ (.tail _ (.head _))⟩
  · rintro ⟨a,b⟩ n m
    rcases List.mem_cons.mp m with rfl|m
    · exact a
    rcases List.mem_cons.mp m with rfl|m
    · exact b
    cases m

def screen (delta : Int) (g : Group) :=
  Bank.test BookBankGap.actual delta (containsRow g false) (containsRow g true)

theorem screen_iff (delta : Int) (g : Group) :
    screen delta g = true ↔ (Sub Bank.pair g → 0 ≤ delta ∧ delta ≤ 30) := by
  rw [sub_iff,← contains_iff,← contains_iff,← BookBankGap.actual_range,
    ← BookBankGap.test_exact,screen,Bank.test]
  cases containsRow g false <;> cases containsRow g true <;> simp

end Obligations.Audit.BookDiagnosis
