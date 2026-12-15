import Audit.BookAwardRange
namespace Obligations.Audit.BookEarlySale
open Surety BookFill BookFill.ChargeTests ClaimTransfer
set_option maxRecDepth 12288
set_option maxHeartbeats 8000000

def faceAmount (d : Distribution) := min 600 d.remaining.surety

theorem capRace (d : Distribution) :
    noticedRace (sample (faceAmount d)) = noticedRace d := by
  have eq : (assignedValue (sample (faceAmount d)) provedIV).holderLeft =
      (assignedValue d provedIV).holderLeft := by
    change min 600 (min 600 d.remaining.surety) = min 600 d.remaining.surety
    omega
  unfold noticedRace portionRace
  rw [eq]
  rfl

def awardData (d : Distribution) (k left : Nat) :=
  ∃ p, awardPosition d k = .ok (some p) ∧ p.right = continued.id ∧ p.debtor = continued.debtor ∧
    p.holder = some continued.holder ∧ p.assigned = left ∧
    p.assigned + p.discharged = (assignedValue d provedIV).holderLeft ∧ p.actuallyReceived = 0

theorem awardRead (d : Distribution) (k : Nat) (h : awardTest (faceAmount d) k = true) :
    awardData d k (dueAfter d.remaining.surety k) := by
  have eq : awardPosition (sample (faceAmount d)) k = awardPosition d k := by
    unfold awardPosition
    rw [capRace]
  have cap : min 600 (faceAmount d) = (assignedValue d provedIV).holderLeft := by
    change min 600 (min 600 d.remaining.surety) = min 600 d.remaining.surety
    omega
  unfold awardTest dueAfter at h
  rw [eq,cap] at h
  cases he : awardPosition d k with
  | error e => rw [he] at h; contradiction
  | ok o =>
    cases o with
    | none => rw [he] at h; contradiction
    | some p =>
      rw [he] at h
      exact ⟨p,he,of_decide_eq_true h⟩

theorem awardUnique {d : Distribution} {k x y : Nat} (a : awardData d k x) (b : awardData d k y) : x = y := by
  obtain ⟨p,h,_,_,_,u,_⟩ := a
  obtain ⟨q,g,_,_,_,v,_⟩ := b
  rw [h] at g
  cases g
  exact u.symm.trans v

variable (e : Edit) (cash k : Nat)
local notation "D" => allocation e cash

def awardDue := dueAfter (D).remaining.surety k

theorem due_eq :
    awardDue e cash k = min 500 (900 - junior e cash) - k := by
  have eq := (amounts e cash).2.1
  unfold awardDue dueAfter
  omega

theorem awardPaid (all : span allCredits 1 601) (ok : k ≤ 150) (live : junior e cash < 1000) :
    awardData D k (awardDue e cash k) := by
  have eq := (amounts e cash).2.1
  have face : 1 ≤ faceAmount D ∧ faceAmount D < 601 := by unfold faceAmount; omega
  apply awardRead
  exact fromInterval _ 0 151 (all _ face.1 face.2) k (Nat.zero_le _) (by omega)

end Obligations.Audit.BookEarlySale
