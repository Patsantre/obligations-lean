import Audit.BookCellRow
namespace Obligations.Audit.BookCell
open EvidenceCopies
set_option maxRecDepth 8192
set_option maxHeartbeats 2000000
set_option synthInstance.maxSize 512
open BookIndemnity BookApportion

def lo (p : String) (r : Line) := if r.body.pool = p then low r else 0
def hi (p : String) (r : Line) := if r.body.pool = p then high r else 0
def rules (p : String) (a : Policy) (r : Line) : String → Nat → Bool :=
  if r.body.pool = p then a r.key else fun _ _ => true
def charge (ks : List String) (m : Matrix) := fun r : Line => sum (m r.key) ks

def plan (p : String) (a : Policy) (ks : List String) (xs : Book) (c : Amounts) (t : Nat) (m : Matrix) :=
  (∀ r ∈ xs, lo p r ≤ charge ks m r ∧ charge ks m r ≤ hi p r ∧
    ∀ j ∈ ks, rules p a r j (m r.key j) = true) ∧
  total p (charge ks m) xs = t ∧ ∀ j ∈ ks, used p xs m j ≤ c j

def rest (c x : Amounts) : Amounts := fun j => c j - x j

variable (p : String) (a : Policy) (ks : List String) (r : Line) (rs : Book)
  (c : Amounts) (t : Nat)

theorem unchanged (m : Matrix) (x : Amounts) (sep : Separate (r::rs)) :
    plan p a ks rs c t (put r x m) ↔ plan p a ks rs c t m := by
  have e : ∀ y ∈ rs, put r x m y.key = m y.key := fun y hy => if_neg (sep.1 _ hy)
  have s := same_total rs p (charge ks (put r x m)) (charge ks m)
    (by intro y hy; simp [charge,e y hy])
  have v (j) : used p rs (put r x m) j = used p rs m j :=
    same_total rs p _ _ (by intro y hy; simp [column,e y hy])
  simp only [plan,s,v]
  apply and_congr_left
  intro _
  apply forall_congr'
  intro y
  apply forall_congr'
  intro hy
  simp [charge,e y hy]

theorem zero_else (m : Matrix) (bound : charge ks m r ≤ hi p r) :
    (if r.body.pool = p then charge ks m r else 0) = charge ks m r ∧
    ∀ j ∈ ks, (if r.body.pool = p then m r.key j else 0) = m r.key j := by
  by_cases e : r.body.pool = p
  · simp [e]
  simp only [hi,e,if_false,charge] at bound ⊢
  exact ⟨by omega,fun j h => by have z := part ks (m r.key) j h; omega⟩

theorem decompose (m : Matrix) :
    plan p a ks (r::rs) c t m ↔
      lo p r ≤ charge ks m r ∧ charge ks m r ≤ min t (hi p r) ∧
      legal c (rules p a r) ks (charge ks m r) (m r.key) ∧
      plan p a ks rs (rest c (m r.key)) (t-charge ks m r) m := by
  constructor
  · rintro ⟨all,eq,cols⟩
    obtain ⟨l,h,pol⟩ := all r (.head _)
    obtain ⟨first,each⟩ := zero_else p ks r m h
    rw [total,first] at eq
    have b (j) (mem : j ∈ ks) : m r.key j + used p rs m j ≤ c j := by
      have v := cols j mem
      change (if r.body.pool = p then m r.key j else 0) + used p rs m j ≤ c j at v
      rwa [each j mem] at v
    refine ⟨l,by omega,⟨rfl,fun j mem => ⟨?_,pol j mem⟩⟩,
      fun x h => all x (.tail _ h),by omega,fun j mem => ?_⟩
    · have := b j mem; omega
    · have := b j mem; unfold rest; omega
  rintro ⟨l,h,⟨_,legalRow⟩,tail,eq,cols⟩
  have hi' : charge ks m r ≤ hi p r := by omega
  obtain ⟨first,each⟩ := zero_else p ks r m hi'
  refine ⟨?_,?_,?_⟩
  · intro x mem
    cases mem with
    | head => exact ⟨l,hi',fun j u => (legalRow j u).2⟩
    | tail _ u => exact tail x u
  · rw [total,first]; omega
  intro j mem
  change (if r.body.pool = p then m r.key j else 0) + used p rs m j ≤ c j
  rw [each j mem]
  have z := cols j mem
  have b := (legalRow j mem).1
  unfold rest at z
  omega

end Obligations.Audit.BookCell
