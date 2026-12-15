import Audit.BookSharedHistoryFamily
namespace Obligations.Audit.BookSharedHistory
open BookSemantic BookUnified BookBeneficiary
variable {I : Type}
set_option maxHeartbeats 1500000
set_option maxRecDepth 8192

theorem pairwise (a : I → Input) (ok : ∀ i, model.admissible (a i)) :
    (∃ o, ∀ i, realizes (a i) o) ↔
      ∀ i j, ∃ o, realizes (a i) o ∧ realizes (a j) o := by
  constructor
  · rintro ⟨o,h⟩ i j
    exact ⟨o,h i,h j⟩
  intro pairs
  apply (family a ok).mpr
  intro i j x hx y hy
  obtain ⟨o,hi,hj⟩ := pairs i j
  unfold fits
  rw [← (read _ o hi).2 x hx,← (read _ o hj).2 y hy]
  exact (read _ o hi).1 _ _

def together (xs : List Input) := check (xs.bind observations)

theorem member (xs : List Input) (p : Point) :
    p ∈ xs.bind observations ↔ ∃ a ∈ xs, p ∈ observations a := by
  induction xs with
  | nil => simp [List.bind]
  | cons a xs ih =>
    change p ∈ observations a ++ xs.bind observations ↔ _
    have cat (ys : List Point) : p ∈ ys ++ xs.bind observations ↔
        p ∈ ys ∨ p ∈ xs.bind observations := by
      induction ys with
      | nil => simp
      | cons q ys tail => simp [tail,or_assoc]
    rw [cat,ih]
    simp

theorem exact (xs : List Input) (ok : ∀ a ∈ xs, model.admissible a) :
    together xs = true ↔ ∃ o, ∀ a ∈ xs, realizes a o := by
  let a := fun i : {z // z ∈ xs} => i.val
  rw [together,check_iff]
  constructor
  · intro c
    have co : coherent (fun i => observations (a i)) := by
      intro i j x hx y hy
      exact c x ((member xs _).mpr ⟨i.val,i.property,hx⟩) y
        ((member xs _).mpr ⟨j.val,j.property,hy⟩)
    obtain ⟨o,h⟩ := (family a (fun i => ok _ i.property)).mpr co
    exact ⟨o,fun z hz => h ⟨z,hz⟩⟩
  rintro ⟨o,h⟩ x hx y hy
  obtain ⟨i,m,u⟩ := (member xs _).mp hx
  obtain ⟨j,n,v⟩ := (member xs _).mp hy
  unfold fits
  rw [← (read _ o (h i m)).2 x u,← (read _ o (h j n)).2 y v]
  exact (read _ o (h i m)).1 _ _

def one (r : BookCoercion.Reading) (n b : Nat) := sample r [⟨n,b⟩]

theorem samePayment (r : BookCoercion.Reading) :
    let a := one r 410 25
    let b := one r 412 28
    model.admissible a ∧ model.admissible b ∧
    (∃ x, realizes a x ∧ x.delta = 20) ∧ (∃ y, realizes b y ∧ y.delta = 20) ∧
    ¬ ∃ o, realizes a o ∧ realizes b o := by
  intro a b
  have ha : model.admissible a :=
    ⟨rfl,rfl,(chronology _ [⟨410,25⟩]).mp (by decide)⟩
  have hb : model.admissible b :=
    ⟨rfl,rfl,(chronology _ [⟨412,28⟩]).mp (by decide)⟩
  refine ⟨ha,hb,(exhaustive a ha 20).mp ?_,(exhaustive b hb 20).mp ?_,?_⟩
  · change 20 ∈ solutions [⟨410,25⟩]
    decide
  · change 20 ∈ solutions [⟨412,28⟩]
    decide
  rintro ⟨o,x,y⟩
  have u : o.share 410 = 25 := (read _ _ x).2 ⟨410,25⟩ (by simp [observations,anchors,a,one,sample])
  have v : o.share 412 = 28 := (read _ _ y).2 ⟨412,28⟩ (by simp [observations,anchors,b,one,sample])
  have := (read _ _ x).1 412 410
  omega

end Obligations.Audit.BookSharedHistory
