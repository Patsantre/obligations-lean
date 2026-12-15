import Audit.BookEnumerateMoney
namespace Obligations.Audit.BookEnumerate
open Consistency Composition Paragraphs ParagraphFields RegistryIdentity BookReadings
open IndependentGuarantee.BeneficiaryLiability
set_option maxRecDepth 8192
set_option maxHeartbeats 1500000

open GuaranteeLossConsistency

def divisions (p : Shares) (n : Nat) :=
  (interval (n - (p.principal+p.surety)) (min n p.bank)).bind fun i =>
    (interval (n-i-p.surety) (min (n-i) p.principal)).map fun j =>
      Shares.mk i j (n-i-j)

theorem divisions_exact (p : Shares) (n : Nat) (s : Shares) :
    s ∈ divisions p n ↔ feasible p n s := by
  simp only [divisions,BookJointChoice.bind_mem,List.mem_map,interval_exact]
  constructor
  · rintro ⟨i,h,j,g,rfl⟩
    simp only [feasible,Shares.total]
    omega
  rcases s with ⟨x,y,z⟩
  simp only [feasible,Shares.total]
  intro h
  exact ⟨x,by omega,y,by omega,by rw [show n-x-y = z by omega]⟩

def losses (h : History) :=
  match h.established with
  | none => divisions h.pockets h.loss
  | some s => [s]

theorem losses_exact (a : Assessment History Unit) (valid : model.admissible a) (s : Shares) :
    s ∈ losses a.history ↔ Witness model a s := by
  have eq : Witness model a s ↔ model.possible a s := ⟨And.left,loss_witness a valid s⟩
  rw [eq]
  change _ ↔ feasible a.history.pockets a.history.loss s ∧
    ∀ v, a.history.established = some v → v = s
  cases e : a.history.established with
  | none => simp [losses,e,divisions_exact]
  | some y =>
    simp only [losses,e,List.mem_cons,List.not_mem_nil,or_false,Option.some.injEq]
    exact ⟨fun h => ⟨h.symm ▸ valid.2 y e,fun v b => b.symm.trans h.symm⟩,fun h => (h.2 y rfl).symm⟩

end Obligations.Audit.BookEnumerate
