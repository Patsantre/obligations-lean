import Audit.RedressInclusive
import Audit.RedressReplayTests
namespace Obligations.Audit.RedressInclusiveTests
open IndependentGuarantee Variation GuarantorLiability PacketCoverTests RedressTests
open RedressReplayTests RedressReplay
def partialFile (cap : Nat) :=
  {capped with
    original := {capped.original with liabilityLimit := .includingPrincipal cap}
    caseData := {capped.caseData with receipts :=
      [{receipt with demand := "Б",quantity := 49980},{receipt with quantity := 49990}]}}
def run (i : Bool) (r : Nat) := assess (partialFile 100115) (fileFor i) (reserve (data i) r) rates seen
open RedressInclusive
def snapshot (cap : Nat) := ((partialFile cap).stateAt seen).toOption.get (by rfl)
def due (i : Bool) : Basis String String :=
  {charge with
    performance := Money.paymentDuty "банк" "покупатель"
      (Transfer.mk (.money "RUB")) (if i then 20 else 10)}

def limit (ample : Bool) := if ample then 100115 else 100084

set_option maxHeartbeats 800000 in
theorem prepared (ample i : Bool) :
    RedressInclusive.Ready (partialFile (limit ample)) (fileFor i) (data i) seen rates
      (snapshot (limit ample)) (limit ample) (due i) common := by
  constructor
  · intro r
    cases ample <;> cases i <;> rfl
  · cases ample <;> cases i <;> exact ⟨_,rfl⟩
  · rfl
  · apply RedressRecords.copy
    cases ample <;> cases i <;> rfl

theorem threshold (ample : Bool) :
    (∃ plan, RedressInclusive.Runs (partialFile (limit ample)) seen [false,true] fileFor data
      (fun _ => rates) due plan ∧
      100085 + ReturnCapacity.sum plan [false,true] ≤ limit ample) ↔ ample = true := by
  have c := fits (partialFile (limit ample)) seen (snapshot (limit ample)) (limit ample)
    common 99970 [false,true] fileFor data (fun _ => rates) due
    (by simp [ReturnCapacity.distinct]) (by cases ample <;> rfl) (fun i _ => prepared ample i)
  have x : fixed common 99970 [false,true] due = 100085 := rfl
  rw [x] at c
  rw [c]
  cases ample <;> decide

theorem divisions (n : Nat) :
    RedressInclusive.Runs (partialFile 100115) seen [false,true] fileFor data
      (fun _ => rates) due (fun i => if i then n else 30-n) ↔ n ≤ 30 := by
  rw [RedressInclusive.feasible (partialFile 100115) seen (snapshot 100115) 100115 common
    99970 [false,true] fileFor data (fun _ => rates) due _ (by rfl) (fun i _ => prepared true i)]
  have eq : claims seen (snapshot 100115) common fileFor due =
      (fun i : Bool => if i then 60 else 55) := by
    funext i
    cases i <;> rfl
  rw [eq]
  exact RedressPoolTests.allocations n

def extra (i : Bool) (r : Nat) := (run i r).toOption.map RedressPool.net

theorem omitted_principal :
    extra false 15 = some 35 ∧ extra true 15 = some 25 ∧
    100115 < 100085 + 35 + 25 ∧
    extra false 35 = some 15 ∧ extra true 25 = some 15 ∧
    100085 + 15 + 15 = 100115 := ⟨rfl,rfl,by decide,rfl,rfl,rfl⟩

def audit (l r : Nat) :=
  match run false l,run true r with
  | .ok a,.ok b =>
    let result := fun i : Bool => if i then b else a
    let reservations := fun i : Bool => some (if i then r else l)
    some (RedressPool.checkReserves [false,true] (fun i => RedressPool.net (result i)) reservations,
      RedressInclusive.check 100115 common 99970 [false,true] result reservations)
  | _,_ => none

theorem wrong_scope :
    extra false 0 = some 50 ∧ extra true 50 = some 0 ∧
    100085 + 50 = 100115 + 20 ∧
    audit 0 50 = some (true,false) ∧ audit 35 25 = some (false,true) :=
  ⟨rfl,rfl,rfl,rfl,rfl⟩

theorem paragraph (i : Bool) :
    ∃ out, let e := reserve (data i) (if i then 25 else 35)
           assess (partialFile 100115) (fileFor i) e rates seen = .ok out ∧
           RedressPool.net out = 15 ∧
           RedressCharge.External (partialFile 100115) (fileFor i) e seen (snapshot 100115)
             out (.includingPrincipal 100115) (85 - out.satisfied) 0 common := by
  have g : Grounded (data i) (due i) := by
    exact ⟨fun _ => ⟨rfl,rfl⟩,fun _ => rfl⟩
  have result : RedressInclusive.Runs (partialFile 100115) seen [false,true] fileFor data
      (fun _ => rates) due (fun _ => 15) := by
    have eq : (fun i : Bool => if i then 15 else 30-15) = fun _ => 15 := by
      funext j
      cases j <;> rfl
    have v := (divisions 15).mpr (by decide)
    rwa [eq] at v
  obtain ⟨out,ok,_,n⟩ := result i (by cases i <;> simp)
  have res : reserved [false,true] due (fun _ => 15) i = (if i then 25 else 35) := by
    cases i <;> rfl
  rw [res] at ok
  exact ⟨out,ok,n,RedressInclusive.registered _ _ _ _ _ _ _ _ _ (prepared true i) g _ out ok⟩

end Obligations.Audit.RedressInclusiveTests
