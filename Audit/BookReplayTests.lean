import Audit.BookReplayFamily
namespace Obligations.Audit.BookFill.ChargeTests
open Surety BookReadings BookSanctionTests BookChronology Consistency BookSuretyPayment Portfolio
set_option maxRecDepth 8192
set_option maxHeartbeats 3500000
open Composition Identity
variable {I : Type} (kind : I → Bool) (diff : I → Int) (bounded : ∀ i, 0 ≤ diff i ∧ diff i ≤ 30)

def documents {Doc : Type} (document : I → Doc) (i j : I) (k : Topic) : Prop :=
  match k with
  | .distribution => document i = document j
  | _ => True

theorem by_document {Doc : Type} (document : I → Doc) :
    JointlyRealizable (together105 (familyAt kind diff bounded) (documents document)) ↔
      ∀ i j, document i = document j → diff i = diff j :=
  family_exact kind diff bounded _

theorem same_document {Doc : Type} (document : I → Doc) (readDelta : Doc → Int)
    (bounds : ∀ i, 0 ≤ readDelta (document i) ∧ readDelta (document i) ≤ 30) :
    JointlyRealizable (together105 (familyAt kind (fun i => readDelta (document i)) bounds)
      (documents document)) :=
  (by_document ..).mpr (fun _ _ eq => congrArg readDelta eq)

def adjustments (a b : Fin 31) : Bool → Int
  | false => a.val
  | true => b.val

theorem in_range (a b : Fin 31) (i : Bool) : 0 ≤ adjustments a b i ∧ adjustments a b i ≤ 30 := by
  cases i <;> simp only [adjustments] <;> omega

def acceptsPair (a b : Fin 31) := a == b

theorem pair_decision (a b : Fin 31) :
    JointlyRealizable (together105 (familyAt id (adjustments a b) (in_range a b)) (fun _ _ _ => True)) ↔
      acceptsPair a b = true := by
  rw [all_answers]
  unfold acceptsPair
  rw [beq_iff_eq]
  constructor
  · intro test
    have e := test false true
    simp only [adjustments] at e
    exact Fin.ext (Int.ofNat.inj e)
  rintro rfl i j
  cases i <;> cases j <;> rfl

def ids : List (Fin 31) :=
  (List.range 31).map fun n => ⟨n % 31,Nat.mod_lt _ (by decide)⟩

theorem full_range31 (i : Fin 31) : i ∈ ids := by
  apply List.mem_map.mpr
  refine ⟨i.val,?_,Fin.ext (Nat.mod_eq_of_lt i.isLt)⟩
  rw [show List.range 31 = [0,1,2,3,4,5,6,7,8,9,10,11,12,13,14,15,16,17,18,19,20,21,22,23,24,25,26,27,28,29,30] from rfl]
  simp only [List.mem_cons,List.not_mem_nil,or_false]
  omega

def acceptedCount : Nat :=
  (ids.bind fun i => ids.filter (acceptsPair i)).length

theorem pair_count : acceptedCount = 31 := by decide

theorem common17 :
    let ds := familyAt (id : Bool → Bool) (fun _ => 17) (by intro _; exact (show (0 : Int) ≤ 17 ∧ (17 : Int) ≤ 30 by decide))
    consistentFacts ds pendingPair ∧ JointlyRealizable (together105 ds (fun _ _ _ => True)) := by
  constructor
  · apply (facts_exact ..).mpr
    exact fun _ _ h => congrArg pendingPair h
  exact (all_answers ..).mpr (fun _ _ => rfl)

theorem separate0and30 :
    let ds := familyAt (id : Bool → Bool) (adjustments 0 30) (in_range 0 30)
    JointlyRealizable (together105 ds (documents id)) ∧
      ¬ JointlyRealizable (together105 ds (fun _ _ _ => True)) := by
  exact ⟨(by_document ..).mpr (fun _ _ h => congrArg (adjustments 0 30) h),
    fun joint => (show acceptsPair 0 30 ≠ true by decide) ((pair_decision ..).mp joint)⟩

end Obligations.Audit.BookFill.ChargeTests
