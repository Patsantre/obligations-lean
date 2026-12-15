import Obligations.BeneficiaryLiability
namespace Obligations.Audit.BookFinding
open IndependentGuarantee.BeneficiaryLiability
set_option maxRecDepth 8192
set_option maxHeartbeats 3000000

def same (a b : Finding) :=
  a.payableAnyway = b.payableAnyway ∧ ∀ g, g ∈ a.grounds ↔ g ∈ b.grounds

theorem same_iff (a b : Finding) : a.sameConclusion b = true ↔ same a b := by
  simp only [Finding.sameConclusion,Bool.and_eq_true,beq_iff_eq,List.all_eq_true,decide_eq_true_iff,same]
  exact ⟨fun h => ⟨h.1,fun g => ⟨h.2.1 g,h.2.2 g⟩⟩,
    fun h => ⟨h.1,fun g => (h.2 g).mp,fun g => (h.2 g).mpr⟩⟩

theorem reflexive (a : Finding) : same a a := ⟨rfl,fun _ => Iff.rfl⟩
theorem symmetric {a b : Finding} (h : same a b) : same b a :=
  ⟨h.1.symm,fun g => (h.2 g).symm⟩
theorem transitive {a b c : Finding} (h : same a b) (k : same b c) : same a c :=
  ⟨h.1.trans k.1,fun g => (h.2 g).trans (k.2 g)⟩

theorem repeatGround (a : Finding) (g : Basis) (m : g ∈ a.grounds) :
    a.sameConclusion {a with grounds := g :: a.grounds} = true := by
  apply (same_iff ..).mpr
  refine ⟨rfl,fun k => ⟨List.Mem.tail _,?_⟩⟩
  intro h
  rcases List.mem_cons.mp h with rfl|ok
  · exact m
  exact ok

theorem permute (a : Finding) (xs : List Basis) (eq : ∀ g, g ∈ a.grounds ↔ g ∈ xs) :
    a.sameConclusion {a with grounds := xs} = true :=
  (same_iff ..).mpr ⟨rfl,eq⟩

end Obligations.Audit.BookFinding
