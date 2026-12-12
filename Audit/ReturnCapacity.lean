import Audit.DatedObservations
import Audit.TraceCover

namespace Obligations.Audit.ReturnCapacity
open IndependentGuarantee.Variation DatedObservations
variable {K : Type} [DecidableEq K]

def sum (f : K → Nat) : List K → Nat
  | [] => 0
  | i :: is => f i + sum f is

def distinct : List K → Prop
  | [] => True
  | i :: is => i ∉ is ∧ distinct is

def fill (cap : K → Nat) : List K → Nat → K → Nat
  | [],_,_ => 0
  | i :: is,n,k => if k = i then min n (cap i) else fill cap is (n - cap i) k

theorem sum_eq (ids : List K) (f g : K → Nat) (eq : ∀ k ∈ ids, f k = g k) :
    sum f ids = sum g ids := by
  induction ids with
  | nil => rfl
  | cons i is ih =>
    rw [sum,sum,eq i (.head _),ih (fun k m => eq k (.tail _ m))]

theorem sum_le (ids : List K) (f g : K → Nat) (le : ∀ k ∈ ids, f k ≤ g k) :
    sum f ids ≤ sum g ids := by
  induction ids with
  | nil => exact Nat.le_refl _
  | cons i is ih => exact Nat.add_le_add (le _ (.head _)) (ih (fun k m => le _ (.tail _ m)))

theorem add (ids : List K) (f g : K → Nat) :
    sum (fun i => f i + g i) ids = sum f ids + sum g ids := by
  induction ids with
  | nil => rfl
  | cons i is ih => simp only [sum,ih]; omega

theorem sub (ids : List K) (f g : K → Nat) (le : ∀ i ∈ ids, g i ≤ f i) :
    sum (fun i => f i - g i) ids + sum g ids = sum f ids := by
  rw [← add]
  exact sum_eq _ _ _ (fun i m => Nat.sub_add_cancel (le i m))

theorem fill_ok (cap : K → Nat) (ids : List K) (n : Nat) (d : distinct ids)
    (room : n ≤ sum cap ids) :
    sum (fill cap ids n) ids = n ∧ (∀ i, fill cap ids n i ≤ cap i) ∧
    ∀ i, i ∉ ids → fill cap ids n i = 0 := by
  induction ids generalizing n with
  | nil => exact ⟨(Nat.eq_zero_of_le_zero room).symm,fun _ => Nat.zero_le _,fun _ _ => rfl⟩
  | cons i is ih =>
    rw [sum] at room
    obtain ⟨e,l,z⟩ := ih (n-cap i) d.2 (by omega)
    refine ⟨?_,?_,?_⟩
    · have eq : sum (fill cap (i :: is) n) is = sum (fill cap is (n-cap i)) is := by
        apply sum_eq
        intro k hk
        have ne : k ≠ i := fun h => d.1 (h ▸ hk)
        simp [fill,ne]
      rw [sum,eq,e,fill,if_pos rfl]
      omega
    · intro k
      rw [fill]
      split
      · subst k; exact Nat.min_le_right ..
      · exact l _
    · intro k h
      simp only [List.mem_cons,not_or] at h
      simp [fill,h.1,z k h.2]

abbrev Row (K : Type) := Reimbursement K
structure Posting (K : Type) where
  row : Row K
  share : K → Nat

def amount (rs : List (Row K)) (t : Moment) :=
  rs.foldr (fun r n => if t.before r.atTime then n else r.amount + n) 0

def used (ps : List (Posting K)) (t : Moment) (k : K) :=
  ps.foldr (fun p n => if t.before p.row.atTime then n else p.share k + n) 0

def accounts (ids : List K) (rs : List (Row K)) (ps : List (Posting K)) :=
  ps.map Posting.row = rs ∧ ∀ p ∈ ps,
    sum p.share ids = p.row.amount ∧ ∀ k, k ∉ ids → p.share k = 0

theorem balanced (ids : List K) (ps : List (Posting K)) (t : Moment)
    (h : ∀ p ∈ ps, sum p.share ids = p.row.amount) :
    sum (used ps t) ids = amount (ps.map Posting.row) t := by
  induction ps with
  | nil =>
    clear h
    change sum (fun _ => 0) ids = 0
    induction ids with
    | nil => rfl
    | cons _ is ih => simp only [sum,Nat.zero_add,ih]
  | cons p ps ih =>
    have e := ih (fun q m => h q (.tail _ m))
    cases ht : t.before p.row.atTime
    · have eq : used (p :: ps) t = fun k => p.share k + used ps t k := by
        funext k; simp [used,ht]
      rw [eq,add,h _ (.head _),e]
      simp [amount,ht]
    · have eq : used (p :: ps) t = used ps t := by funext k; simp [used,ht]
      rw [eq,e]
      simp [amount,ht]

def Ordered : List (Row K) → Prop
  | [] => True
  | r :: rs => (∀ s ∈ rs, s.atTime.before r.atTime = false) ∧ Ordered rs

abbrev Capacity (K : Type) := Moment → K → Nat
def Monotone (cap : Capacity K) :=
  ∀ s t, t.before s = false → ∀ k, cap s k ≤ cap t k

def plan (ids : List K) : List (Row K) → Capacity K → List (Posting K)
  | [],_ => []
  | r :: rs,c =>
    let f := fill (c r.atTime) ids r.amount
    ⟨r,f⟩ :: plan ids rs (fun t k => c t k - f k)

def Works (ids : List K) (rs : List (Row K)) (cap : Capacity K) (ps : List (Posting K)) :=
  accounts ids rs ps ∧ ∀ t k, used ps t k ≤ cap t k

theorem invisible (rs : List (Row K)) (t : Moment)
    (all : ∀ s ∈ rs, t.before s.atTime = true) : amount rs t = 0 := by
  induction rs with
  | nil => rfl
  | cons s xs step =>
    have a := all s (.head _)
    simpa [amount,a] using step (fun u m => all u (.tail _ m))

theorem build (ids : List K) (d : distinct ids) (rs : List (Row K)) (ord : Ordered rs)
    (cap : Capacity K) (mono : Monotone cap) (fits : ∀ t, amount rs t ≤ sum (cap t) ids) :
    Works ids rs cap (plan ids rs cap) := by
  induction rs generalizing cap with
  | nil => exact ⟨⟨rfl,by simp [plan]⟩,fun _ _ => Nat.zero_le _⟩
  | cons r rs ih =>
    let f := fill (cap r.atTime) ids r.amount
    let rest := fun t k => cap t k - f k
    have room : r.amount ≤ sum (cap r.atTime) ids := by
      have h := fits r.atTime
      simp [amount,Surety.Moment.before] at h
      omega
    obtain ⟨each,le,zero⟩ := fill_ok _ _ _ d room
    have ok : ∀ t, amount rs t ≤ sum (rest t) ids := by
      intro t
      cases ht : t.before r.atTime with
      | false =>
        have e : sum (rest t) ids + r.amount = sum (cap t) ids := by
          rw [← each]
          exact sub _ _ _ (fun k _ => Nat.le_trans (le k) (mono _ _ ht k))
        have h : r.amount + amount rs t ≤ sum (cap t) ids := by
          simpa [amount,ht] using fits t
        omega
      | true =>
        have all : ∀ s ∈ rs, t.before s.atTime = true := by
          intro s m
          have later := ord.1 s m
          simp [Surety.Moment.before] at ht later ⊢
          omega
        have empty := invisible rs t all
        rw [empty]; exact Nat.zero_le _
    have w := ih ord.2 rest (fun s t h k => Nat.sub_le_sub_right (mono _ _ h k) _) ok
    refine ⟨⟨?_,?_⟩,?_⟩
    · exact congrArg (List.cons r) w.1.1
    · intro p m
      rcases List.mem_cons.mp m with e | tail
      · subst p; exact ⟨each,zero⟩
      · exact w.1.2 _ tail
    · intro t k
      have h : used (plan ids rs rest) t k ≤ cap t k - f k := w.2 t k
      change (if t.before r.atTime then used (plan ids rs rest) t k
        else f k + used (plan ids rs rest) t k) ≤ cap t k
      split
      · omega
      · rename_i ht
        have later : t.before r.atTime = false := Bool.eq_false_iff.mpr ht
        have l : f k ≤ cap t k := Nat.le_trans (le k) (mono _ _ later k)
        omega

end Obligations.Audit.ReturnCapacity
