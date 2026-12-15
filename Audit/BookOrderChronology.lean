import Audit.BookOrderReview
namespace Obligations.Audit.BookFill.Sales.Timed.OrderAudit
open Consistency Composition BookReadings BookChronology Identity Events Surety Origin
variable {P I K : Type} [DecidableEq P]
namespace Timeline
variable {a : Archive P} {rows : List (Notice String)}
variable (ds : I → Draft a rows) (policy : Policy P)
    (vs : I → Input P) (ref : I → Nat) (edge : I → I → Bool)
local notation "keysAt" => keyOf vs ref

def complete105 :=
  ∃ (r : Relation) (ok : explains ds keysAt r), chronological r ∧
    JointlyRealizable (Fixed.shared (chosen ds keysAt r ok) policy (fun i l => edge i l = true))

def checkAll (j : Journal String P) (rows : List (Notice String)) (vs : I → Input P)
    (ref : I → Nat) (edge : I → I → Bool) (ids : List I) :=
  (review j rows vs ref ids).map fun pass => pass && mutually j rows vs ids edge

theorem separate_checks (ids : List I) :
    checkAll a.journal rows vs ref edge ids = some true ↔
      review a.journal rows vs ref ids = some true ∧ check a.journal rows vs keysAt ids edge = some true := by
  unfold checkAll check
  cases h : review a.journal rows vs ref ids with
  | none => simp
  | some b =>
    cases b
    · simp
    rw [weak _ _ _ _ _ h]
    simp

theorem joint_exact :
    complete105 ds policy vs ref edge ↔
    (∃ r, chronological r ∧ ∀ i, accepts (observations ds keysAt i) r) ∧
      Fixed.consistent (fun i l => edge i l = true) (proposed ds policy) := by
  constructor
  · rintro ⟨r,ok,c,h⟩
    rw [Fixed.shared105,computed] at h
    exact ⟨⟨r,c,ok⟩,h⟩
  rintro ⟨⟨r,c,ok⟩,h⟩
  exact ⟨r,ok,c,(Fixed.shared105 ..).mpr (by rw [computed]; exact h)⟩

theorem all_orders (h : filed ds policy vs) :
    complete105 ds policy vs ref edge ↔
      ∀ ids : List I, checkAll a.journal rows vs ref edge ids = some true := by
  have link := filed_linked ds policy vs h
  have eq (ids : List I) :
      review a.journal rows vs ref ids = some true ↔ feasible (observations ds keysAt) ids = true := by
    rw [review_exact,feasible_exact]
    simp only [projected ds keysAt vs link]
  simp only [separate_checks,eq,forall_and]
  rw [← global_exact,← check_all ds keysAt policy vs edge h,shared_exact,joint_exact]
  exact ⟨fun ⟨⟨r,c,ok⟩,same⟩ => ⟨⟨r,c,ok⟩,⟨r,ok⟩,same⟩,
    fun ⟨result,_,same⟩ => ⟨result,same⟩⟩

theorem finite105 (h : filed ds policy vs) (ids : List I) (cover : ∀ i, i ∈ ids) :
    checkAll a.journal rows vs ref edge ids = some true ↔ complete105 ds policy vs ref edge := by
  rw [separate_checks,review_exact,check105 ds keysAt policy vs ids edge h cover,
    shared_exact,joint_exact]
  simp only [projected ds keysAt vs (filed_linked ds policy vs h)]
  exact ⟨fun ⟨⟨r,c,ok⟩,_,same⟩ => ⟨⟨r,c,fun i => ok i (cover i)⟩,same⟩,
    fun ⟨⟨r,c,ok⟩,same⟩ => ⟨⟨r,c,fun i _ => ok i⟩,⟨r,ok⟩,same⟩⟩
end Timeline
end Obligations.Audit.BookFill.Sales.Timed.OrderAudit
