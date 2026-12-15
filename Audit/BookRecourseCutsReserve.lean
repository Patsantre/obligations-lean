import Audit.BookRecourseCutsBox
namespace Obligations.Audit.BookRecourseCuts
open PluralObligation Recourse BookSolidaryCuts BookDemand BookLossShare
open PluralObligation.Account (ExternalEvent)
set_option maxHeartbeats 4000000
set_option maxRecDepth 8192
variable {n g k face : Nat}
open BookMatrix (Vector drop)

structure Case (n face : Nat) where
  division : Division n face
  payer : Fin n
  failed : Fin n
  other : failed ≠ payer
  loss : Nat
  within : loss ≤ division.amount failed
  receipts : List (Vector n)

variable (u : Case n face)

def settled (v : Vector n) :=
  v u.payer = 0 ∧ v u.failed + u.loss = u.division.amount u.failed

def enough (b : Vector n) :=
  bonus u.failed u.loss b ∧
  ∀ v ∈ u.receipts, settled u v ∧ ∀ j, v j ≤ burden u.division u.failed u.loss b j

def floorFor (vs : List (Vector n)) (j : Fin n) :=
  vs.foldr (fun v r => max (required u.division u.failed u.loss v j) r) 0

def floor := floorFor u u.receipts
def cap := spread u.failed 1
def rest := u.loss % (n-1)

theorem minimum (vs : List (Vector n)) (j : Fin n) (b : Vector n) :
    floorFor u vs j ≤ b j ↔ ∀ v ∈ vs, v j ≤ burden u.division u.failed u.loss b j := by
  induction vs with
  | nil => simp [floorFor]
  | cons v vs ih =>
    rw [List.forall_mem_cons,← ih,credit_iff]
    change max (required u.division u.failed u.loss v j) (floorFor u vs j) ≤ b j ↔ _
    omega

theorem enoughExact (b : Vector n) :
    enough u b ↔ (∀ v ∈ u.receipts, settled u v) ∧ box (floor u) (cap u) (rest u) b := by
  constructor
  · rintro ⟨⟨h,e⟩,v⟩
    exact ⟨fun p m => (v p m).1,fun i =>
      ⟨(minimum u _ i b).mpr (fun p m => (v p m).2 i),h i⟩,e⟩
  rintro ⟨valid,h,e⟩
  exact ⟨⟨fun i => (h i).2,e⟩,fun p m =>
    ⟨valid p m,fun j => (minimum u _ j b).mp (h j).1 p m⟩⟩

def accepts :=
  (u.receipts.all fun v => decide (v u.payer = 0 ∧ v u.failed + u.loss = u.division.amount u.failed)) &&
  (BookSharedMatrix.every n fun j => decide (floor u j ≤ cap u j)) &&
  decide (sumMembers n (floor u) ≤ rest u ∧ rest u ≤ sumMembers n (cap u))

theorem acceptsExact : accepts u = true ↔ ∃ b, enough u b := by
  simp only [accepts,Bool.and_eq_true,List.all_eq_true,BookSharedMatrix.everyExact,
    decide_eq_true_eq,enoughExact,settled]
  constructor
  · rintro ⟨⟨h,ok⟩,l,r⟩
    exact ⟨_,h,built _ _ _ ok l r⟩
  rintro ⟨b,h,e⟩
  have t := (boxExact ..).mp ⟨b,e⟩
  exact ⟨⟨h,t.1⟩,t.2⟩

def allows (j : Fin n) (x : Nat) :=
  accepts u && decide (floor u j ≤ x ∧ x ≤ cap u j ∧
    sumMembers n (drop (floor u) j) + x ≤ rest u ∧ rest u ≤ sumMembers n (drop (cap u) j) + x)

theorem allowsExact (j : Fin n) (x : Nat) :
    allows u j x = true ↔ ∃ b, enough u b ∧ b j = x := by
  rw [allows,Bool.and_eq_true,acceptsExact,decide_eq_true_eq]
  constructor
  · rintro ⟨⟨b,k⟩,h⟩
    obtain ⟨s,t⟩ := (enoughExact ..).mp k
    obtain ⟨v,a,e⟩ := (atCell _ _ _ ((boxExact ..).mp ⟨b,t⟩).1 j x).mpr h
    exact ⟨v,(enoughExact ..).mpr ⟨s,a⟩,e⟩
  rintro ⟨b,h,e⟩
  have t := ((enoughExact ..).mp h).2
  exact ⟨⟨b,h⟩,(atCell _ _ _ ((boxExact ..).mp ⟨b,t⟩).1 j x).mp ⟨b,t,e⟩⟩

end Obligations.Audit.BookRecourseCuts
