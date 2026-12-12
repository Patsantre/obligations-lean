import Audit.CapitalCuts

namespace Obligations.Audit.CapitalReview
open IndependentGuarantee.Variation ReturnCapacity ReturnRegister CapitalCuts DatedObservations
variable {K : Type} [DecidableEq K]

theorem single (ls : Lines K) (cs : List (Row K)) (n : Nat)
    (h : creditedCapital ls.reverse cs = .ok n) (t : Moment) (k : K) :
    direct cs t k ≤ gross ls t k := by
  let w := fun (s : Moment) (i : K) => byTime s t && decide (i = k)
  let v := fun r : Row K => byTime r.atTime t && decide (r.demand = some k)
  have ok : closed w v := by
    intro r l e hv
    simp [v,byTime] at hv
    simp [eligible,byTime,hv.2,Option.all] at e
    simp [w,byTime,le_trans e.1 hv.1,e.2]
  have b := (bound w v ok ls.reverse cs n h).1
  rw [rev] at b
  have a : sum (cost v) cs = direct cs t k := by
    clear h b
    induction cs with
    | nil => rfl
    | cons r rs ih => rw [sum,ih]; cases e : t.before r.atTime <;>
        simp [sum,ih,cost,v,byTime,direct,tally,e]
  have g : sum (value w) ls = gross ls t k := by
    clear h b
    induction ls with
    | nil => rfl
    | cons l ls ih => rw [sum,ih]; cases e : t.before l.atTime <;>
        simp [sum,ih,value,w,byTime,gross,tally,e]
  rwa [a,g] at b

theorem attained (v : Moment → Nat) (t : Moment) (ds : List Moment) :
    ∃ s : Moment, s.before t = false ∧ low v t ds = v s := by
  induction ds with
  | nil => exact ⟨t,by simp [Surety.Moment.before],rfl⟩
  | cons d ds ih =>
    cases e : d.before t with
    | true => simpa [low,e] using ih
    | false =>
      by_cases le : v d ≤ low v t ds
      · exact ⟨d,e,by simp [low,e,Nat.min_eq_left le]⟩
      simpa [low,e,Nat.min_eq_right (show low v t ds ≤ v d by omega)] using ih

theorem zeros (xs : List K) (f : K → Nat) (h : ∀ i ∈ xs, f i = 0) : sum f xs = 0 := by
  induction xs with
  | nil => rfl
  | cons i is ih => rw [sum,h _ (.head _),ih (fun _ m => h _ (.tail _ m)),Nat.zero_add]

theorem spike (xs : List K) (d : distinct xs) (i : K) (m : i ∈ xs) (f : K → Nat)
    (off : ∀ j, i ≠ j → f j = 0) : sum f xs = f i := by
  induction xs with
  | nil => cases m
  | cons j js ih =>
    rw [sum]
    rcases List.mem_cons.mp m with rfl | m
    · rw [zeros js f (fun k hk => off _ (fun e => d.1 (e.symm ▸ hk))),Nat.add_zero]
    · rw [off j (fun e => d.1 (e ▸ m)),Nat.zero_add,ih d.2 m]

def visible (u : K → Moment) (s : Moment) (k : K) := byTime s (u k)
def chosen (u : K → Moment) (t : Moment) (r : Row K) :=
  match r.demand with
  | none => byTime r.atTime t
  | some i => visible u r.atTime i

theorem cut (u : K → Moment) (t : Moment) (later : ∀ k, (u k).before t = false) :
    closed (visible u) (chosen u t) := by
  intro r l e v
  cases h : r.demand with
  | none =>
    simp [chosen,h,byTime] at v
    simp [eligible,byTime,h,Option.all] at e
    simp [visible,byTime,le_trans (le_trans e v) (later l.demand)]
  | some i =>
    simp [chosen,h,visible,byTime] at v
    simp [eligible,byTime,h,Option.all] at e
    simp [visible,byTime,← e.2,le_trans e.1 v]

theorem line_total (ls : Lines K) (xs : List K) (d : distinct xs) (u : K → Moment)
    (mem : ∀ i ∈ ls.map RecoveryLine.demand, i ∈ xs) :
    sum (value (visible u)) ls = sum (fun k => gross ls (u k) k) xs := by
  induction ls with
  | nil => exact (zeros xs _ (fun _ _ => rfl)).symm
  | cons l ls ih =>
    let f := fun k => if (u k).before l.atTime then 0 else
        if l.demand = k then l.reimbursable else 0
    have e : (fun k => gross (l :: ls) (u k) k) =
        (fun k => f k + gross ls (u k) k) := by
      funext k
      cases h : (u k).before l.atTime <;> simp [gross,tally,f,h]
    have s := spike xs d l.demand (mem _ (.head _)) f (by intro j ne; simp [f,ne])
    rw [sum,ih (fun _ m => mem _ (.tail _ m)),e,add,s]
    cases h : (u l.demand).before l.atTime <;> simp [value,visible,f,byTime,h]

def openCost (t : Moment) (r : Row K) := if t.before r.atTime then 0 else r.amount

theorem total_free (cs : List (Row K)) (t : Moment) :
    amount (free cs) t = sum (fun r => if r.demand.isSome then 0 else openCost t r) cs := by
  rw [← free_total]
  generalize free cs = rs
  induction rs with
  | nil => rfl
  | cons r rs ih =>
    rw [sum,← ih]
    cases e : t.before r.atTime <;> simp [amount,e,openCost]

theorem row_total (cs : List (Row K)) (xs : List K) (d : distinct xs) (u : K → Moment)
    (t : Moment) (mem : ∀ i ∈ cs.filterMap Reimbursement.demand, i ∈ xs) :
    sum (cost (chosen u t)) cs =
      amount (free cs) t + sum (fun k => direct cs (u k) k) xs := by
  rw [total_free]
  induction cs with
  | nil =>
    rw [zeros xs (fun k => direct [] (u k) k) (fun _ _ => rfl)]
    rfl
  | cons r rs ih =>
    let f := fun k => if (u k).before r.atTime then 0 else
        if r.demand = some k then r.amount else 0
    have e : (fun k => direct (r :: rs) (u k) k) =
        (fun k => f k + direct rs (u k) k) := by
      funext k
      cases h : (u k).before r.atTime <;> simp [direct,tally,f,h]
    rw [sum,sum,e,add]
    cases h : r.demand with
    | none =>
      simp only [List.filterMap,h] at mem
      rw [ih mem,zeros xs f (by intro k _; simp [f,h])]
      cases a : t.before r.atTime <;> simp [cost,chosen,byTime,openCost,h,a,Nat.add_assoc]
    | some i =>
      simp only [List.filterMap,h] at mem
      rw [ih (fun _ m => mem _ (.tail _ m)),spike xs d i (mem _ (.head _)) f
        (by intro j ne; simp [f,h,ne])]
      cases a : (u i).before r.atTime <;>
        simp [cost,chosen,visible,byTime,f,h,a,Nat.add_assoc,Nat.add_left_comm]

def Fits (ls : Lines K) (cs : List (Row K)) :=
  (∀ t k, direct cs t k ≤ gross ls t k) ∧
  ∀ (t : Moment) (u : K → Moment), (∀ k, (u k).before t = false) →
    amount (free cs) t + sum (fun k => direct cs (u k) k) (ids ls cs) ≤
      sum (fun k => gross ls (u k) k) (ids ls cs)

theorem fits_of_plan (ls : Lines K) (cs : List (Row K)) (ps : List (Posting K))
    (h : Legal ls cs ps) : Fits ls cs := by
  refine ⟨fun t k => Nat.le_trans (Nat.le_add_right ..) (h.2 t k),?_⟩
  intro t u past
  have b := balanced _ ps t (fun p m => (h.1.2 p m).1)
  rw [h.1.1] at b
  rw [← b,← add]
  apply sum_le
  intro k _
  have l := used_mono ps t (u k) (past k) k
  have r := h.2 (u k) k
  omega

theorem sufficient (ls : Lines K) (cs : List (Row K)) (h : Fits ls cs) :
    review ls cs = true := by
  simp only [review,List.all_eq_true,Bool.and_eq_true,decide_eq_true_eq]
  intro t _
  refine ⟨fun k _ => h.1 t k,?_⟩
  have pick (k : K) : ∃ s : Moment, s.before t = false ∧ cap ls cs t k = spare ls cs k s :=
    attained _ _ _
  let u := fun k => Classical.choose (pick k)
  have spec (k) : (u k).before t = false ∧ cap ls cs t k = spare ls cs k (u k) :=
    Classical.choose_spec (pick k)
  have b := h.2 t u (fun k => (spec k).1)
  have e := sub (ids ls cs) (fun k => gross ls (u k) k) (fun k => direct cs (u k) k)
    (fun k _ => h.1 _ _)
  have q : cap ls cs t = (fun k => gross ls (u k) k - direct cs (u k) k) :=
    funext (fun k => (spec k).2)
  rw [q]
  rw [← e] at b
  exact Nat.le_of_add_le_add_right b

theorem fits_iff (ls : Lines K) (cs : List (Row K)) :
    Fits ls cs ↔ ∃ ps, Legal ls cs ps :=
  ⟨fun h => ⟨_,sound _ _ (sufficient _ _ h)⟩,fun ⟨ps,h⟩ => fits_of_plan _ _ ps h⟩

theorem accepted (ls : Lines K) (cs : List (Row K)) (n : Nat)
    (h : creditedCapital ls.reverse cs = .ok n) : review ls cs = true := by
  apply sufficient
  refine ⟨single ls cs n h,?_⟩
  intro t u past
  have b := (bound _ _ (cut u t past) ls.reverse cs n h).1
  rw [rev] at b
  have d : distinct (ids ls cs) := nodup _
  rw [line_total ls _ d u (fun i m => (mem_keys ..).mpr (List.mem_append_of_mem_left _ m)),
    row_total cs _ d u t (fun i m => (mem_keys ..).mpr (List.mem_append_of_mem_right _ m))] at b
  exact b

end Obligations.Audit.CapitalReview
