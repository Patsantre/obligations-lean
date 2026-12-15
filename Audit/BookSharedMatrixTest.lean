import Audit.BookSharedMatrixJoin
namespace Obligations.Audit.BookSharedMatrix
open BookMatrix PluralObligation Consistency Composition
set_option maxHeartbeats 4000000
set_option maxRecDepth 8192
variable {n m : Nat}

def every : (k : Nat) → (Fin k → Bool) → Bool
  | 0, _ => true
  | k+1, p => p 0 && every k (fun i => p i.succ)

theorem everyExact (k : Nat) (p : Fin k → Bool) :
    every k p = true ↔ ∀ i, p i = true := by
  induction k with
  | zero => exact ⟨fun _ i => Fin.elim0 i,fun _ => rfl⟩
  | succ k ih =>
    rw [every,Bool.and_eq_true,ih]
    exact ⟨fun u i => Fin.cases u.1 u.2 i,fun u => ⟨u 0,fun i => u i.succ⟩⟩

variable (r : Vector n) (c : Vector m) (ps : List (Matrix n m))

def test := decide (sumMembers n r = sumMembers m c) &&
  (every n fun i => decide (debits (peak ps) i ≤ r i)) &&
  (every m fun j => decide (receipts (peak ps) j ≤ c j))

theorem testExact : test r c ps = true ↔ ∃ x, common r c ps x := by
  simp only [existsExact,test,Bool.and_eq_true,everyExact,decide_eq_true_eq,valid,within,and_assoc]

def make := add (peak ps) (build n (freeRows r ps) (freeCols c ps))

theorem sound (ok : test r c ps = true) : common r c ps (make r c ps) := by
  have v := (existsExact ..).mp ((testExact ..).mp ok)
  exact rebuild _ _ _ _ ((remainder ..).mpr
    ⟨v.2,built _ _ (same_remaining _ _ _ v.1 v.2)⟩)

def singleSide (v : Vector n) :=
  every n fun i => decide (v i = 0 ∨ v i = sumMembers n v)

def determined := test r c ps &&
  (singleSide (freeRows r ps) || singleSide (freeCols c ps))

theorem determinedExact :
    determined r c ps = true ↔ ∃ x, common r c ps x ∧ ∀ y, common r c ps y → y = x := by
  simp only [determined,Bool.and_eq_true,Bool.or_eq_true,singleSide,everyExact,
    decide_eq_true_eq,testExact]
  constructor
  · rintro ⟨⟨x,h⟩,u⟩
    have ok := (existsExact ..).mp ⟨x,h⟩
    exact ⟨x,h,fun y k => (unique _ _ _ ok).mpr u y x k h⟩
  rintro ⟨x,h,e⟩
  have ok := (existsExact ..).mp ⟨x,h⟩
  exact ⟨⟨x,h⟩,(unique _ _ _ ok).mp (fun u v a b => (e u a).trans (e v b).symm)⟩

structure Entry (n m : Nat) where
  branch : BookElectionCourse.Version
  info : Facts
  paid : Matrix n m

def money (w : Entry n m) (i : Option Nat) (d : Nat) :=
  BookElectionCourse.permits (BookElectionCourse.report w.branch) i (d,false)

def checkMoney (w : Entry n m) (i : Option Nat) (d : Nat) :=
  decide (i ∈ BookElectionCourse.dates w.branch) &&
  decide ((d,false) ∈ BookElectionCourse.choices w.branch i)

theorem moneyExact (w : Entry n m) (i : Option Nat) (d : Nat) :
    checkMoney w i d = true ↔ money w i d := by
  simp only [checkMoney,money,BookElectionCourse.permitsExact,BookElectionCourse.allowed,
    Bool.and_eq_true,decide_eq_true_eq]

end Obligations.Audit.BookSharedMatrix
