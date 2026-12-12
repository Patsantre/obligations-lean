import Audit.RedressRerun
import Audit.RedressPoolTests

namespace Obligations.Audit.RedressReplayTests
open IndependentGuarantee Variation GuarantorLiability PacketCoverTests RedressTests
open RedressPoolTests RedressReplay

def state := (capped.stateAt seen).toOption.get (by rfl)
def common := ((facts.withCoverPayments book).posted state.initial seen).toOption.get (by rfl)
def data (i : Bool) :=
  ({facts with
    demand := if i then "Б" else "Т",
    losses := if i then facts.losses.map (fun x => ("второй убыток",Prod.snd x)) else facts.losses}).withCoverPayments book
def fileFor (i : Bool) := if i then second else proc
def charge : Basis String String := ⟨none,0,0,0,0,100⟩

theorem prepared (i : Bool) :
    Ready capped (fileFor i) (data i) seen rates state 115 charge common := by
  constructor
  · intro r
    cases i <;> rfl
  · cases i
    · exact ⟨award 75,overbooked.1⟩
    · exact ⟨otherAward 70,overbooked.2.1⟩
  · rfl
  · apply RedressRecords.copy
    cases i <;> rfl

theorem all_splits (n : Nat) :
    Runs capped seen [false,true] fileFor data (fun _ => rates)
      (fun i => if i then n else 30-n) ↔ n ≤ 30 := by
  rw [feasible capped seen state 115 common [false,true] fileFor data (fun _ => rates)
    (fun _ => charge) _ (fun i _ => prepared i)]
  have eq : (fun i => demand (fileFor i) seen state charge common) =
      (fun i : Bool => if i then 60 else 55) := by
    funext i
    cases i <;> rfl
  rw [eq]
  exact allocations n

def uncertain (r : Nat) :=
  evaluate {capped with original := {capped.original with liabilityLimit := .additional 150}}
    {facts with conduct := .unresolved, reservedForOthers := some r}

theorem unresolved_boundary :
    uncertain 10 = .ok (award 100) ∧ uncertain 11 = .error .limit ∧
    uncertain 0 = .ok (award 100) := ⟨rfl,rfl,rfl⟩

end Obligations.Audit.RedressReplayTests
