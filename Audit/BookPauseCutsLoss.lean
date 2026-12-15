import Audit.BookPauseCutsFile
namespace Obligations.Audit.BookPauseCuts
open IndependentGuarantee IndependentGuarantee.GuaranteeResponse
open BookReviewCuts
open Surety (Moment)
set_option maxHeartbeats 6000000
set_option maxRecDepth 8192
set_option quotPrecheck false

open BookBeneficiary

def origin (xs : List Point) := (⟨0,0⟩ : Point) :: xs
def valid (amount : Nat) (xs : List Point) :=
  xs.all fun x => decide (x.reimbursed ≤ amount)

def feasible (amount : Nat) (xs : List Point) (loss : Nat) :=
  (∀ x ∈ xs, x.reimbursed ≤ amount) ∧ ∃ f, consistent amount loss xs f

def low (amount : Nat) (xs : List Point) := lower (origin xs) amount
def high (amount : Nat) (xs : List Point) := upper (origin xs) amount amount

theorem endpoint (amount loss : Nat) (xs : List Point) :
    compatible (anchors amount loss xs) ↔
      compatible (origin xs) ∧ low amount xs ≤ loss ∧ loss ≤ high amount xs := by
  have flip : compatible (anchors amount loss xs) ↔
      compatible (⟨amount,loss⟩ :: origin xs) := by
    simp only [compatible,anchors,origin,List.mem_cons]
    simp [or_left_comm]
  rw [flip,BookBeneficiary.insert,low,high,upper_ge]
  constructor
  · rintro ⟨c,l,u⟩
    have e := u ⟨0,0⟩ (by simp [origin])
    exact ⟨c,l,by simpa using e,u⟩
  exact fun h => ⟨h.1,h.2.1,h.2.2.2⟩

theorem range (amount loss : Nat) (xs : List Point) :
    feasible amount xs loss ↔
      (valid amount xs && check (origin xs)) = true ∧
        low amount xs ≤ loss ∧ loss ≤ high amount xs := by
  simp only [feasible,Bool.and_eq_true,valid,List.all_eq_true,decide_eq_true_eq,check_iff]
  constructor
  · rintro ⟨bounded,f,ok⟩
    have h := ((possible amount loss xs amount _ (Nat.le_refl _)).mp ⟨f,ok,rfl⟩).1
    obtain ⟨c,l,u⟩ := (endpoint ..).mp h
    exact ⟨⟨bounded,c⟩,l,u⟩
  rintro ⟨⟨bounded,c⟩,l,u⟩
  have h := (endpoint ..).mpr ⟨c,l,u⟩
  obtain ⟨f,ok,_⟩ := (possible amount loss xs amount _ (Nat.le_refl _)).mpr
    ⟨h,Nat.le_refl _,nonempty amount loss xs amount (Nat.le_refl _) h⟩
  exact ⟨bounded,f,ok⟩

theorem identified (amount loss : Nat) (xs : List Point) :
    (feasible amount xs loss ∧ ∀ n, feasible amount xs n → n = loss) ↔
      (valid amount xs && check (origin xs)) = true ∧
        low amount xs = loss ∧ high amount xs = loss := by
  simp only [range]
  constructor
  · rintro ⟨⟨c,l,u⟩,one⟩
    exact ⟨c,one _ ⟨c,Nat.le_refl _,Nat.le_trans l u⟩,one _ ⟨c,Nat.le_trans l u,Nat.le_refl _⟩⟩
  rintro ⟨c,l,u⟩
  rw [l,u]
  exact ⟨⟨c,Nat.le_refl _,Nat.le_refl _⟩,fun n h => Nat.le_antisymm h.2.2 h.2.1⟩

end Obligations.Audit.BookPauseCuts
