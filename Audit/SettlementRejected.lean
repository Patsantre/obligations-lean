import Audit.SettlementExtension

namespace Obligations.Audit.SettlementExtension
open Consistency Composition ParagraphFields Paragraphs SettlementPaths LocalVariants
variable (b : Basis) (debt cash : Nat) (a : Date)

open VariantEnumeration

def totals : List (Option Nat) :=
  match solver b.number with
  | none => []
  | some s => (s.run b.args (atCut b a)).map b.value

def rejected := (totals b a).filter (fun n => decide (n ≠ some debt))

theorem totals_iff (ok : Valid b a) (n : Option Nat) :
    n ∈ totals b a ↔ ∃ x, Witness (instanceAt b.number b.args).model (atCut b a) x ∧
      b.value x = n := by
  unfold totals
  split
  · rename_i h
    have impossible := (fixed_iff _).mp h
    rw [b.variableResult] at impossible
    contradiction
  rename_i solver _
  rw [List.mem_map]
  apply exists_congr
  intro x
  rw [solver.exact b.args (atCut b a) ok.2 x]

theorem rejected_iff (ok : Valid b a) (n : Option Nat) :
    n ∈ rejected b debt a ↔ n ≠ some debt ∧
      ∃ x, Witness (instanceAt b.number b.args).model (atCut b a) x ∧ b.value x = n := by
  rw [rejected,List.mem_filter,totals_iff _ _ ok,decide_eq_true_eq,and_comm]

theorem fast (ok : Valid b a) :
    rejected b debt a = [] ↔ scan b debt cash a ok.1 = none := by
  rw [criterion b debt cash a ok]
  constructor
  · intro empty x w
    apply Classical.byContradiction
    intro ne
    have hit := (rejected_iff b debt a ok _).mpr ⟨ne,x,w,rfl⟩
    rw [empty] at hit
    contradiction
  intro all
  cases e : rejected b debt a with
  | nil => rfl
  | cons n ns =>
    obtain ⟨ne,x,w,rfl⟩ := (rejected_iff b debt a ok n).mp (by rw [e]; exact .head _)
    exact False.elim (ne (all x w))

theorem any (ok : Valid b a) :
    some debt ∈ totals b a ↔ run b debt cash a ok.1 = true := by
  rw [SettlementPaths.criterion b debt cash a ok]
  exact totals_iff b a ok _

theorem noVacuity (ok : Valid b a) (stable : rejected b debt a = []) :
    run b debt cash a ok.1 = true := by
  obtain ⟨x,w⟩ := (instanceAt b.number b.args).registered.realizable (entry b.number).proved
    (atCut b a) ok.2
  exact (SettlementPaths.criterion _ _ _ _ ok).mpr
    ⟨x,w,(criterion _ _ _ _ ok).mp ((fast _ _ cash _ ok).mp stable) x w⟩

end Obligations.Audit.SettlementExtension
