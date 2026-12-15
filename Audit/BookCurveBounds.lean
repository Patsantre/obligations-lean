import Audit.BookCurveExtend
namespace Obligations.Audit.BookCurve
open BookUnified BookBeneficiary BookSemantic Consistency
set_option maxRecDepth 8192
set_option maxHeartbeats 2000000

def bounds (xs : List Point) (n : Nat) :=
  let ps := anchors 450 50 xs
  (lower ps n, upper ps n (50+(n-450)))

theorem all_values (a : Input) (ha : model.admissible a) (n b : Nat) :
    (∃ x, realizes a x ∧ x.share n = b) ↔
      (bounds a.history.rows n).1 ≤ b ∧ b ≤ (bounds a.history.rows n).2 := by
  let ps := anchors 450 50 a.history.rows
  change _ ↔ lower ps n ≤ b ∧ b ≤ upper ps n (50+(n-450))
  rw [upper_ge]
  constructor
  · rintro ⟨x,h,rfl⟩
    obtain ⟨al,rows,_⟩ := recover a x h
    have u (r : Point) (m : r ∈ ps) : x.share n ≤ r.attributable + (n-r.reimbursed) := by
      rw [← rows r m]
      exact al _ _
    exact ⟨lower_min ps x.share al rows n,u ⟨450,50⟩ (by simp [ps,anchors]),u⟩
  · rintro ⟨lo,_,hi⟩
    have ok := (BookBeneficiary.insert ps n b).mpr ⟨(valid _ ha.2.2).2,lo,hi⟩
    let f := lower (⟨n,b⟩ :: ps)
    have h : extendsRows f (⟨n,b⟩ :: ps) := interpolates _ ok
    exact ⟨allocate f,extend a f (lower_allowed _) (fun r m => h r (.tail _ m)),h ⟨n,b⟩ (.head _)⟩

theorem ordered (a : Input) (ha : model.admissible a) (n : Nat) :
    (bounds a.history.rows n).1 ≤ (bounds a.history.rows n).2 := by
  have h := realization a (valid _ ha.2.2)
  obtain ⟨l,u⟩ := (all_values a ha n _).mp ⟨_,h,rfl⟩
  exact Nat.le_trans l u

def gap (xs : List Point) (n : Nat) := decide ((bounds xs n).1 < (bounds xs n).2)

theorem ambiguity (a : Input) (ha : model.admissible a) (n : Nat) :
    model.gap a (.principal n) ↔ gap a.history.rows n = true := by
  rw [gap,decide_eq_true_eq]
  constructor
  · rintro ⟨x,y,hx,hy,both,ne⟩
    have left := (all_values a ha n (x.share n)).mp
      ⟨x,⟨hx,fun r c v h => (both r c v h).1⟩,rfl⟩
    have right := (all_values a ha n (y.share n)).mp
      ⟨y,⟨hy,fun r c v h => (both r c v h).2⟩,rfl⟩
    change (x.share n : Int) ≠ y.share n at ne
    omega
  intro lt
  obtain ⟨x,hx,ex⟩ := (all_values a ha n _).mpr ⟨Nat.le_refl _,Nat.le_of_lt lt⟩
  obtain ⟨y,hy,ey⟩ := (all_values a ha n _).mpr ⟨Nat.le_of_lt lt,Nat.le_refl _⟩
  refine ⟨x,y,hx.1,hy.1,fun r k v h => ⟨hx.2 r k v h,hy.2 r k v h⟩,?_⟩
  change (x.share n : Int) ≠ y.share n
  omega

end Obligations.Audit.BookCurve
