import Audit.OwnBalance

namespace Obligations.Audit.OwnCopies
open IndependentGuarantee.Cover OwnRecords OwnAccount ReturnCapacity
open Surety (Moment)
open IndependentGuarantee (Terms)
variable {K V P : Type} [DecidableEq K] [DecidableEq V] [DecidableEq P]

def Copy (raw xs : Rows K V) := distinct (xs.map Prod.fst) ∧ ∀ x, x ∈ xs ↔ x ∈ raw

theorem lookup (xs : Rows K V) (d : distinct (xs.map Prod.fst)) (i : K) (u : V) :
    xs.lookup i = some u ↔ (i,u) ∈ xs := by
  refine ⟨found _ _ _,?_⟩
  intro m
  induction xs with
  | nil => cases m
  | cons x xs ih =>
    obtain ⟨k,v⟩ := x
    rcases List.mem_cons.mp m with e | m
    · cases e
      simp [List.lookup]
    · have ne : i ≠ k := fun h => d.1 (List.mem_map.mpr ⟨(i,u),m,h⟩)
      simp [List.lookup,(beq_eq_false_iff_ne ..).mpr ne,ih d.2 m]

theorem same_lookup {raw xs ys : Rows K V} (a : Copy raw xs) (b : Copy raw ys) (k : K) :
    xs.lookup k = ys.lookup k := by
  have eq (v) : xs.lookup k = some v ↔ ys.lookup k = some v := by
    rw [lookup xs a.1,lookup ys b.1,a.2,b.2]
  cases h : xs.lookup k with
  | some v => exact ((eq v).mp h).symm
  | none =>
    cases e : ys.lookup k with
    | none => rfl
    | some v => have bad := (eq v).mpr e; rw [h] at bad; contradiction

theorem normal {raw xs : Rows K V} (a : Copy raw xs) : ∃ ys, normalize raw = .ok ys := by
  have aux (rs acc : Rows K V) (sub : ∀ x ∈ rs, x ∈ xs) (prev : ∀ x ∈ acc, x ∈ xs) :
      ∃ ys, List.forIn.loop add rs acc = .ok ys := by
    induction rs generalizing acc with
    | nil => exact ⟨acc,rfl⟩
    | cons x rs ih =>
      obtain ⟨k,v⟩ := x
      have m := sub _ (.head _)
      have rest := fun y (h : y ∈ rs) => sub y (.tail _ h)
      rw [List.forIn.loop]
      cases e : acc.lookup k with
      | none =>
        have step : OwnRecords.add (k,v) acc = .ok (.yield ((k,v) :: acc)) := by simp [OwnRecords.add,e]
        rw [step]
        exact ih ((k,v) :: acc) rest (by
          intro y mem
          rcases List.mem_cons.mp mem with rfl | mem
          · exact m
          exact prev _ mem)
      | some u =>
        have eq := (lookup xs a.1 k u).mpr (prev _ (found _ _ _ e))
        rw [(lookup xs a.1 k v).mpr m] at eq
        cases eq
        have step : OwnRecords.add (k,v) acc = .ok (.yield acc) := by simp [OwnRecords.add,e]
        rw [step]
        exact ih acc rest prev
  obtain ⟨ys,e⟩ := aux raw [] (fun _ m => (a.2 _).mpr m) (by simp)
  exact ⟨ys,by rw [loop,e]; rfl⟩

theorem commute {α β : Type} (xs : List α) (ys : List β) (f : α → β → Nat) :
    sum (fun x => sum (f x) ys) xs = sum (fun y => sum (fun x => f x y) xs) ys := by
  induction xs with
  | nil => exact (CapitalReview.zeros ys _ (fun _ _ => rfl)).symm
  | cons x xs ih =>
    simp only [sum,ih]
    rw [ReturnCapacity.add]

theorem same_sum {raw xs ys : Rows K V} (a : Copy raw xs) (b : Copy raw ys) (v : K × V → Nat) :
    sum v xs = sum v ys := by
  let f := fun (x y : K × V) => if x.1 = y.1 then v x else 0
  have one {zs : Rows K V} (d : Copy raw zs) (x : K × V) (m : x ∈ raw)
      (g : K × V → Nat) (zero : ∀ y, x.1 ≠ y.1 → g y = 0) : sum g zs = g x := by
    let val := fun k => if k = x.1 then g x else 0
    have e : sum g zs = sum (fun y => val y.1) zs := by
      apply sum_eq
      intro y mem
      by_cases h : x.1 = y.1
      · have u := (lookup zs d.1 x.1 x.2).mpr ((d.2 _).mpr m)
        rw [h,(lookup zs d.1 y.1 y.2).mpr mem] at u
        have eq : x = y := Prod.ext h (Option.some.inj u).symm
        subst y
        simp [val]
      simp [val,Ne.symm h,zero y h]
    have mapped (ws : Rows K V) : sum (fun y => val y.1) ws = sum val (ws.map Prod.fst) := by
      induction ws with
      | nil => rfl
      | cons z zs ih => rw [sum,ih]; rfl
    rw [e,mapped,CapitalReview.spike _ d.1 x.1 (List.mem_map.mpr ⟨x,(d.2 x).mpr m,rfl⟩)
      val (by intro k h; simp [val,Ne.symm h])]
    simp [val]
  have left : sum v xs = sum (fun x => sum (f x) ys) xs := by
    apply sum_eq
    intro x m
    rw [one b x ((a.2 _).mp m) (f x) (by intro y h; simp [f,h])]
    simp [f]
  rw [left,commute]
  apply sum_eq
  intro y m
  rw [one a y ((b.2 _).mp m) (fun x => f x y) (by intro x h; simp [f,Ne.symm h])]
  simp [f]

variable (a : Account K P) (g : Terms K P) (cash : K) (t : Moment)

def Sound (xs : List (Entry K P)) (ys : List (Back K)) :=
  Copy (expenses a g cash t) xs ∧ Copy (returns a t) ys ∧
  (∀ x ∈ ys, linked g xs x) ∧ ∀ e ∈ xs, good g ys e

theorem same_back {raw xs ys : List (Back K)} (a : Copy raw xs) (b : Copy raw ys) :
    back xs = back ys := by
  funext k
  rw [OwnBalance.back_sum,OwnBalance.back_sum,same_sum a b]

theorem same_total {raw xs ys : List (Entry K P)} (x : Copy raw xs) (y : Copy raw ys)
    (rs : List (Back K)) :
    total a g t rs xs = total a g t rs ys := by
  let l := line a g t rs
  have formula (zs : List (Entry K P)) : total a g t rs zs =
      ⟨sum (fun e => (l e).paid) zs,sum (fun e => (l e).allowed) zs,
       sum (fun e => (l e).refunded) zs,sum (fun e => (l e).due) zs⟩ := by
    induction zs with
    | nil => rfl
    | cons z zs ih =>
      change plus (l z) (total a g t rs zs) = _
      rw [ih]
      rfl
  rw [formula,formula,same_sum x y,same_sum x y,same_sum x y,same_sum x y]

theorem raw_iff (b : LiabilityBalance) :
    a.liability g cash t = .ok b ↔
      ∃ xs ys, Sound a g cash t xs ys ∧ b = total a g t ys xs := by
  rw [exact_result]
  constructor
  · rintro ⟨xs,ys,⟨u,v,h⟩,eq⟩
    exact ⟨xs,ys,⟨kept _ _ u,kept _ _ v,h⟩,eq⟩
  · rintro ⟨xs,ys,⟨u,v,l,h⟩,eq⟩
    obtain ⟨xs',ex⟩ := normal u
    obtain ⟨ys',ey⟩ := normal v
    have ux : Copy _ xs' := kept _ _ ex
    have vy : Copy _ ys' := kept _ _ ey
    have ne := same_back v vy
    refine ⟨xs',ys',⟨ex,ey,?_,?_⟩,?_⟩
    · intro x m
      unfold linked
      rw [← same_lookup u ux]
      exact l x ((v.2 x).mpr ((vy.2 x).mp m))
    · intro x m
      unfold good
      rw [← ne]
      exact h x ((u.2 x).mpr ((ux.2 x).mp m))
    · rw [eq,same_total a g t u ux]
      simp only [total,line,ne]

theorem reorder (a' : Account K P)
    (terms : a.agreement = a'.agreement)
    (consent : ∀ c, c ∈ a.consents ↔ c ∈ a'.consents)
    (rows : ∀ x, x ∈ expenses a g cash t ↔ x ∈ expenses a' g cash t)
    (refunds : ∀ x, x ∈ returns a t ↔ x ∈ returns a' t) (b : LiabilityBalance) :
    a.liability g cash t = .ok b ↔ a'.liability g cash t = .ok b := by
  have perm : permission a g t = permission a' g t := by
    funext k
    have h (n : Nat) : permission a g t k ≤ n ↔ permission a' g t k ≤ n := by
      simp only [OwnBalance.permission_bound,consent]
    exact Nat.le_antisymm ((h _).mpr (Nat.le_refl _)) ((h _).mp (Nat.le_refl _))
  simp only [raw_iff,Sound,Copy,rows,refunds,total,line,allowed,agreement,Account.rulesAt,terms,perm]

end Obligations.Audit.OwnCopies
