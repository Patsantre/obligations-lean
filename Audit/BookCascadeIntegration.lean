import Audit.BookCascadeSelect
namespace Obligations.Audit.BookCascade
open BookRefund BookUndue BookPostings BookChronology BookFill
open PersonalLiquidationConsistency (Sequence)
variable (mode : BookCoercion.Reading) (part objected intact yes : Bool) (seq : Sequence)
  (delta : Int) (xs : Lawsuits String String)
set_option maxRecDepth 8192
set_option maxHeartbeats 2500000

variable (x e : Nat) (v : Option Nat) (p : Proof) (rs : List Row)
    (os : Sources) (n m : Nat) (cs : List Case) (ss : List Step) (facts : String → Facts)
local notation "c₀" => heirCase x e v p rs n
local notation "at₀" => stamp 13

def integrated :=
  BookRefund.linked mode part objected intact yes seq delta xs x e v p rs os n m cs (BookCascade.wires ss) ∧
  cleared at₀ (c₀ :: cs) ss facts ∧
  follows (distributed at₀ (c₀ :: cs)) ss (opening (c₀ :: cs))

theorem exact105 :
    integrated mode part objected intact yes seq delta xs x e v p rs os n m cs ss facts ↔
    (0 ≤ delta ∧ delta ≤ 30) ∧ sufficient e v ∧ m = 0 ∧
      verify at₀ at₀ os (c₀ :: cs) ss facts = true := by
  rw [integrated,BookRefund.joint105,exact_check,audit_exact]
  simp only [agreed,and_assoc]

theorem result105 (h : integrated mode part objected intact yes seq delta xs x e v p rs os n m cs ss facts) :
    m = 0 ∧ ∃ out, result ss (opening (c₀ :: cs)) = .ok out ∧
      out "часть" = n ∧ ∀ c ∈ cs, out c.t.id = c.remaining := by
  obtain ⟨_,_,z,ok⟩ := (exact105 ..).mp h
  obtain ⟨out,g,a⟩ := posted _ _ _ _ _ _ ((exact_check ..).mp ok)
  exact ⟨z,out,g,a _ (.head _),fun c mem => a _ (.tail _ mem)⟩

theorem witness105 (b : 0 ≤ delta ∧ delta ≤ 30) :
    integrated mode part objected intact yes seq delta xs 110 15 (some 115) (proof 4)
      (rows "часть" (steps 3 4) (inputs 4 2 2)) (sources (inputs 4 2 2)) 1 0
      (List.drop 1 (reports (steps 3 4) (inputs 4 2 2) (inputs 1 1 1))) (steps 3 4) (policy 4) := by
  rw [exact105]
  exact ⟨b,by simp [sufficient],rfl,three_cases.1⟩

end Obligations.Audit.BookCascade
