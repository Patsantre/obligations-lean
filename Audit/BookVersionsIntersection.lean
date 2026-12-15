import Audit.BookVersionsTests
namespace Obligations.Audit.BookFill.Versions.Tests
open Consistency Composition BookReadings BookChronology Identity Documents
open ChargeTests BookSanctionTests Origin
set_option maxHeartbeats 3500000
set_option maxRecDepth 8192


def intersect (d : Bool → Inputs) : Bool :=
  decide ((d false).penalty = (d true).penalty) &&
    (options (d false)).any fun x => decide (x ∈ options (d true))

theorem intersect_eq (d : Bool → Inputs) : intersect d = Versions.check d joinAll ids := by
  apply Bool.eq_iff_iff.mpr
  rw [Versions.check_exact _ _ ids (by intro i; cases i <;> simp [ids])]
  simp only [intersect,Bool.and_eq_true,decide_eq_true_iff,List.any_eq_true,options_exact]
  constructor
  · rintro ⟨p,x,a,b⟩
    refine ⟨fun _ => x,?_,fun i j => ⟨fun _ => ?_,fun _ => rfl,fun _ => rfl⟩⟩
    · intro i
      cases i <;> assumption
    · cases i <;> cases j <;> first | rfl | exact p | exact p.symm
  rintro ⟨x,ok,same⟩
  have h := same false true
  have eq : x false = x true := by
    have a := h.2.1 rfl
    have b := h.2.2 rfl
    cases e : x false
    cases f : x true
    rw [e,f] at a b
    congr 1
  exact ⟨h.1 rfl,x false,ok false,eq.symm ▸ ok true⟩

def quick (n : Nat) (a b : Int) := intersect (data n a b)

theorem quick_eq (n : Nat) (a b : Int) : quick n a b = run n a b := intersect_eq _

end Obligations.Audit.BookFill.Versions.Tests
