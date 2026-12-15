import Audit.BookRanksTable
namespace Obligations.Audit.BookRanks
open Consistency Composition

open BookCoercion PersonalLiquidationConsistency

/-- Идентификаторы 0 и 1 обозначают соответственно требование старшего
и уже учтённое требование из блока ремонта. -/
def agreement (r : Row) (extra : List (Entry String Nat String)) (knows signed : Bool) :
    Pact String Nat String :=
  ⟨"Д","RUB","старший",8,0,⟨1,"Д","RUB","К",r⟩ :: extra,knows,signed⟩

def scopeExtra (extra : List (Entry String Nat String)) :=
  distinct (1 :: extra.map Entry.id) ∧ ∀ e ∈ extra, e.debtor = "Д" ∧ e.unit = "RUB" ∧
    e.holder ≠ "Д" ∧ e.holder ≠ "старший" ∧ e.id ≠ 0

theorem scope_exact (r : Row) (xs : List (Entry String Nat String)) (k b : Bool) :
    scope (agreement r xs k b) ↔ b = false ∧ scopeExtra xs := by
  simp only [scope,agreement,scopeExtra,List.map,List.forall_mem_cons]
  simp [show "старший" ≠ "Д" by decide,show "К" ≠ "Д" by decide,show "К" ≠ "старший" by decide]

variable (mode : Reading) (part objected intact yes : Bool) (seq : Sequence) (delta : Int)
  (xs : List (Entry String Nat String)) (k b : Bool)

def withBanks :=
  (∀ r, scope (agreement r xs k b)) ∧
    expanded mode part objected intact yes seq delta (xs.map Entry.row)

theorem named105 :
    withBanks mode part objected intact yes seq delta xs k b ↔
      (b = false ∧ scopeExtra xs) ∧ (0 ≤ delta ∧ delta ≤ 30) ∧
        total Row.promised (xs.map Entry.row) ≤ 3 := by
  rw [withBanks,expanded105]
  apply and_congr_left
  intro _
  exact ⟨fun h => (scope_exact _ _ _ _).mp (h ⟨0,0,0,0,by decide,by decide,by decide⟩),
    fun e r => (scope_exact ..).mpr e⟩

theorem named_independent :
    withBanks mode part objected intact yes seq delta xs true b ↔
    withBanks mode part objected intact yes seq delta xs false b := by
  simp only [named105]

theorem connected (h : withBanks mode part objected intact yes seq delta xs k b) (r : Row)
    (out : Intercreditor.Position) (m : matchesRows 8 (r :: xs.map Entry.row) out) :
    valid (agreement r xs k b) out ∧ ¬ bound (agreement r xs k b) "Д" := by
  have sc := h.1 r
  exact ⟨⟨sc,m⟩,outsider _ sc⟩

end Obligations.Audit.BookRanks
