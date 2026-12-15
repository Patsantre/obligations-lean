import Audit.BookQuotaSymmetry
namespace Obligations.Audit.BookQuota
open BookRefund BookUndue BookPostings BookChronology BookFill
open PersonalLiquidationConsistency (Sequence)
variable (mode : BookCoercion.Reading) (part objected intact yes : Bool) (seq : Sequence)
  (delta : Int) (xs : Lawsuits String String)
set_option maxRecDepth 8192
set_option maxHeartbeats 2500000

open BookCascade

variable (x e : Nat) (v : Option Nat) (p : Proof) (rs : List Row)
    (os : Sources) (n m : Nat) (cs : List Case) (ss : List Step) (facts : String → Facts)
local notation "c₀" => heirCase x e v p rs n
local notation "at₀" => stamp 13



theorem quota105
    (h : integrated mode part objected intact yes seq delta xs x e v p rs os n m cs ss facts) :
    m = 0 ∧ ∃ t, admissible ss (opening (c₀ :: cs)) t ∧
      (∀ r, admissible ss (opening (c₀ :: cs)) r → r = t) ∧
      finish t (opening (c₀ :: cs)) "часть" = n ∧
      ∀ c ∈ cs, finish t (opening (c₀ :: cs)) c.t.id = c.remaining := by
  obtain ⟨z,u,g,a,d⟩ := result105 _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ h
  have ok := ready _ _ _ _ h.2.1
  have w := exists_trace ss (opening (c₀ :: cs)) false ok
  refine ⟨z,_,w,fun r f => determined _ _ ok _ g _ _ f w,?_⟩
  rw [final_exact _ _ _ ok g _ w]
  exact ⟨a,d⟩

theorem same_end :
    let b := inputs 1 1 1
    let st := steps 1 0
    let low := ledger false st b
    let high := ledger true st b
    admissible st b low ∧ admissible st b high ∧ low ≠ high ∧
      finish low b = finish high b := by
  dsimp only
  have ok : wellFormed (steps 1 0) := by
    simp [wellFormed,steps,event,groupsFor,names,BookCascade.keys,BookApportion.distinct]
    decide
  refine ⟨exists_trace _ _ _ ok,exists_trace _ _ _ ok,?_,?_⟩
  · intro e
    have a := congrArg (fun t : Trace => (t.map (fun z => z "часть"))) e
    exact (by decide : [0,1] ≠ [1,0]) a
  funext i
  by_cases a : i = "часть"
  · subst i; rfl
  by_cases b : i = "B"
  · subst i; rfl
  by_cases c : i = "C"
  · subst i; rfl
  simp [finish,ledger,reduceBy,inputs,a,b,c]

end Obligations.Audit.BookQuota
