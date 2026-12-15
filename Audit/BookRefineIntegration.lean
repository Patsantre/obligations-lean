import Audit.BookRefinePrefix
namespace Obligations.Audit.BookRefine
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


theorem scaled105 (k : Nat)
    (h : integrated mode part objected intact yes seq delta xs x e v p rs os n m cs ss facts) :
    m = 0 ∧ ∃ out, runAt k ss (opening (c₀ :: cs)) = .ok out ∧
      out "часть" = k*n ∧ ∀ c ∈ cs, out c.t.id = k*c.remaining := by
  obtain ⟨z,u,g,a,d⟩ := result105 _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ h
  refine ⟨z,_,lift_run k _ _ _ (ready _ _ _ _ h.2.1) g,?_,?_⟩
  · simp [times,a]
  intro c mem
  simp [times,d c mem]

end Obligations.Audit.BookRefine
