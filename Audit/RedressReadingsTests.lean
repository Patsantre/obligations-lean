import Audit.RedressReadings
import Audit.RedressInclusiveTests

namespace Obligations.Audit.RedressReadingsTests
open IndependentGuarantee Variation GuarantorLiability PacketCoverTests RedressTests
open RedressReplayTests RedressInclusiveTests RedressReadings GuaranteeResponseConsistency.Liability

def ids := [false,true]
def file := partialFile 100115
def current := snapshot 100115
def row (i : Bool) (n : Nat) (conduct := Conduct.absenceOfIntentProved) : Account :=
  let paid := if i then 40 else 45
  ⟨0,0,100,some (paid + n),conduct,paid⟩

def candidates {J : Type} (js : List J) (key : J → Bool) (accounts : J → Account) :=
  results file seen current 100115 common ids fileFor data due js key accounts
def possible {J : Type} (key : J → Bool) (accounts : J → Account) :=
  Joint file seen current 100115 common ids fileFor data (fun _ => rates) due key accounts

theorem certificate {J : Type} (js : List J) (key : J → Bool) (accounts : J → Account)
    (all : ∀ j, j ∈ js) :
    (∀ x ∈ candidates js key accounts, possible key accounts x) ∧
    ((∃ x, x ∈ candidates js key accounts) ↔ ∃ x, possible key accounts x) :=
  RedressReadings.exact file seen current 100115 common ids fileFor data (fun _ => rates)
    due js key accounts (fun i _ => RedressInclusiveTests.prepared true i)
    (fun _ _ => ⟨fun _ => ⟨rfl,rfl⟩,fun _ => rfl⟩)
    all (fun j => by cases key j <;> simp [ids])

def amounts (xs : List (Bool → Nat)) := xs.map fun x => (x false,x true)
def solo (i : Bool) := candidates [()] (fun _ => i) (fun _ => row i 20)
def double := fun i => row i 20
def mixed := fun i => row i (if i then 20 else 10) .unresolved

theorem computed :
    amounts (solo false) = [(20,10)] ∧ amounts (solo true) = [(10,20)] ∧
    candidates ids id double = [] ∧ amounts (candidates ids id mixed) = [(10,20)] :=
  ⟨rfl,rfl,rfl,rfl⟩

theorem alone (i : Bool) : ∃ x, possible (fun _ : Unit => i) (fun _ => row i 20) x := by
  apply (certificate [()] _ _ (by simp)).2.mp
  cases i <;> exact ⟨_,List.Mem.head _⟩

theorem joint_conflict : ¬∃ x, possible id double x := by
  rw [← (certificate ids id double (fun i => by cases i <;> simp [ids])).2,computed.2.2.1]
  simp

theorem accepted : ∃ x, possible id mixed x ∧ x false = 10 ∧ x true = 20 := by
  have m : (10,20) ∈ amounts (candidates ids id mixed) := by rw [computed.2.2.2]; simp
  obtain ⟨x,mem,eq⟩ := List.mem_map.mp m
  exact ⟨x,(certificate ids id mixed (fun i => by cases i <;> simp [ids])).1 x mem,
    congrArg Prod.fst eq,congrArg Prod.snd eq⟩

end Obligations.Audit.RedressReadingsTests
