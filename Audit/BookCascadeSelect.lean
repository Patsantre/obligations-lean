import Audit.BookCascadeExamples
namespace Obligations.Audit.BookCascade
open BookRefund BookImpute
open BookApportion (Amounts distinct uniqueNames)
open Surety (Moment)
open ClaimTransfer.Statutory (Evidence)
set_option maxRecDepth 8192
set_option maxHeartbeats 2000000

variable (cut seen : Moment) (os : Sources) (ss : List Step) (facts : String → Facts)

def select (fs : List File) :=
  (BookRefund.solve cut seen os (wires ss) fs).filter fun cs => verify cut seen os cs ss facts

theorem selection (fs : List File) (cs : List Case) :
    cs ∈ select cut seen os ss facts fs ↔ aligned fs cs ∧ agreed cut seen os cs ss facts := by
  rw [select,List.mem_filter,solve_exact,exact_check]
  exact ⟨fun h => ⟨h.1.1,h.2⟩,fun h => ⟨⟨h.1,h.2.1⟩,h.2⟩⟩

theorem same_start (fs : List File) (cs ds : List Case)
    (a : aligned fs cs) (b : aligned fs ds) : opening cs = opening ds := by
  induction fs generalizing cs ds with
  | nil =>
    cases cs <;> cases ds <;> first | rfl | contradiction
  | cons f fs ih =>
    cases cs with
    | nil => contradiction
    | cons c cs =>
      cases ds with
      | nil => contradiction
      | cons d ds =>
        have eq := ih cs ds a.2 b.2
        unfold opening at *
        rw [lookup,lookup,eq,a.1.1,b.1.1,a.1.2.1,b.1.2.1]

theorem unique_selected (fs : List File) (cs ds : List Case)
    (a : cs ∈ select cut seen os ss facts fs) (b : ds ∈ select cut seen os ss facts fs) :
    (∀ s ∈ ss, distributed cut cs s = distributed cut ds s) ∧
    ∀ c ∈ cs, ∀ d ∈ ds, c.t.id = d.t.id → c.remaining = d.remaining := by
  obtain ⟨l,h⟩ := (selection ..).mp a
  obtain ⟨r,k⟩ := (selection ..).mp b
  exact agreement _ _ _ _ _ _ _ (same_start fs cs ds l r) h k

end Obligations.Audit.BookCascade
