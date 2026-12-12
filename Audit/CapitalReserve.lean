import Audit.CapitalSweep

namespace Obligations.Audit.CapitalReserve
open IndependentGuarantee.Variation ReturnCapacity ReturnRegister CapitalCuts CapitalReview CapitalSweep
open DatedObservations
variable {K : Type} [DecidableEq K]

def one (k : K) (t : Moment) (s : Moment) (i : K) := byTime s t && decide (i = k)
def named (k : K) (t : Moment) (r : Row K) := byTime r.atTime t && decide (r.demand = some k)
def flat (t : Moment) (s : Moment) (_ : K) := byTime s t
def allBy (t : Moment) (r : Row K) := byTime r.atTime t

def Enough (ls : Lines K) (cs : List (Row K)) (w : Test K) (v : Row K → Bool) :=
  sum (cost v) cs ≤ sum (value w) ls
def Budget (ls : Lines K) (cs : List (Row K)) :=
  (∀ k t, Enough ls cs (one k t) (named k t)) ∧
  ∀ t (u : K → Moment), (∀ k, (u k).before t = false) →
    Enough ls cs (visible u) (chosen u t)
def Pool (ls : Lines K) (cs : List (Row K)) := ∀ t, Enough ls cs (flat t) (allBy t)

theorem initial (ls : Lines K) (cs : List (Row K)) (h : Fits ls cs) :
    Budget ls.reverse cs := by
  constructor
  · intro k t
    have a (rs : List (Row K)) : sum (cost (named k t)) rs = direct rs t k := by
      induction rs with
      | nil => rfl
      | cons r rs ih => rw [sum,ih]; cases e : t.before r.atTime <;>
          simp [cost,named,byTime,direct,tally,e]
    have b (xs : Lines K) : sum (value (one k t)) xs = gross xs t k := by
      induction xs with
      | nil => rfl
      | cons l xs ih => rw [sum,ih]; cases e : t.before l.atTime <;>
          simp [value,one,byTime,gross,tally,e]
    unfold Enough
    rw [rev,a,b]
    exact h.1 t k
  · intro t u past
    have d : distinct (ids ls cs) := nodup _
    unfold Enough
    rw [rev,line_total ls _ d u (fun i m => (mem_keys ..).mpr (List.mem_append_of_mem_left _ m)),
      row_total cs _ d u t (fun i m => (mem_keys ..).mpr (List.mem_append_of_mem_right _ m))]
    exact h.2 t u past

theorem pooled (ls : Lines K) (cs : List (Row K)) (h : Budget ls cs) : Pool ls cs := by
  intro t
  have e : chosen (fun _ : K => t) t = allBy t := by
    funext r
    cases a : r.demand <;> simp [chosen,allBy,a,visible]
  rw [← e]
  exact h.2 t _ (fun _ => by simp [Surety.Moment.before])

def later (t s : Moment) := if t.before s then s else t

theorem byLater (x t s : Moment) : byTime x (later t s) = (byTime x t || byTime x s) := by
  unfold later
  split <;> rename_i h <;> apply Bool.eq_iff_iff.mpr <;>
    simp [byTime,Surety.Moment.before] at h ⊢ <;> omega

theorem selfTime (t : Moment) : byTime t t = true := by simp [byTime,Surety.Moment.before]

theorem transfer (ls : Lines K) (cs : List (Row K)) (r : Row K) (ord : Newest ls)
    (w : Test K) (v : Row K → Bool) (orig : Enough ls (r :: cs) w v)
    (nest : Nested w r)
    (grow : (∃ l, eligible r l = true ∧ w l.atTime l.demand = true) →
      ∃ (w' : Test K) (v' : Row K → Bool), Enough ls (r :: cs) w' v' ∧
        v' r = true ∧ (∀ s, v s = true → v' s = true) ∧ value w' = extend w r) :
    Enough (sweep r ls r.amount) cs w v := by
  unfold Enough at orig ⊢
  rw [sum] at orig
  rcases alternative w r ls r.amount ord nest with le | ⟨hit,le⟩
  · omega
  obtain ⟨w',v',h,e,inc,eq⟩ := grow hit
  have sub : sum (cost v) cs ≤ sum (cost v') cs := by
    apply sum_le
    intro x _
    cases a : v x with
    | false => simp [cost,a]
    | true => simp [cost,a,inc x a]
  unfold Enough at h
  rw [sum,eq,show cost v' r = r.amount by simp [cost,e]] at h
  omega

theorem match_key (r : Row K) (k : K) (h : r.demand = some k) (l : RecoveryLine K) :
    eligible r l = true ↔ r.atTime.before l.atTime = false ∧ k = l.demand := by
  simp [eligible,byTime,h,Option.all]

theorem named_step (ls : Lines K) (cs : List (Row K)) (r : Row K) (k : K)
    (key : r.demand = some k) (ord : Newest ls) (b : Budget ls (r :: cs)) :
    Budget (sweep r ls r.amount) cs := by
  constructor
  · intro i t
    apply transfer ls cs r ord _ _ (b.1 i t)
    · intro l x el wl ex past
      have a := (match_key _ _ key l).mp el
      have c := (match_key _ _ key x).mp ex
      simp [one,byTime] at wl ⊢
      exact ⟨le_trans past wl.1,c.2.symm.trans (a.2.trans wl.2)⟩
    · rintro ⟨l,e,h⟩
      have a := (match_key _ _ key l).mp e
      simp [one] at h
      have eq := a.2.trans h.2
      subst i
      refine ⟨_,_,b.1 k (later t r.atTime),?_,?_,?_⟩
      · simp [named,byLater,key,selfTime]
      · intro s hs
        simp [named] at hs
        simp [named,byLater,hs]
      · funext x
        by_cases hx : x.demand = k
        · simp [value,extend,one,eligible,key,Option.all,hx,byLater]
        · simp [value,extend,one,eligible,key,Option.all,hx,Ne.symm hx]
  · intro t u past
    apply transfer ls cs r ord _ _ (b.2 t u past)
    · intro l x el wl ex before
      have a := (match_key _ _ key l).mp el
      have c := (match_key _ _ key x).mp ex
      simp [visible,byTime,← a.2,← c.2] at wl ⊢
      exact le_trans before wl
    · intro _
      let z := fun i => if i = k then later (u i) r.atTime else u i
      have good (i) : (z i).before t = false := by
        have h := past i
        dsimp only [z,later]
        split
        · split <;> simp [Surety.Moment.before] at * <;> omega
        exact h
      refine ⟨_,_,b.2 t z good,?_,?_,?_⟩
      · simp [chosen,key,visible,z,byLater,selfTime]
      · intro s hs
        cases e : s.demand with
        | none => simpa [chosen,e] using hs
        | some i =>
          simp [chosen,e,visible] at hs
          by_cases eq : i = k <;> simp [chosen,e,visible,z,eq,byLater,hs] at * <;> exact Or.inl hs
      · funext x
        by_cases hx : x.demand = k
        · simp [value,extend,visible,eligible,key,Option.all,hx,z,byLater]
        · simp [value,extend,visible,eligible,key,Option.all,hx,z,Ne.symm hx]

theorem pool_step (ls : Lines K) (cs : List (Row K)) (r : Row K)
    (key : r.demand = none) (ord : Newest ls) (b : Pool ls (r :: cs)) :
    Pool (sweep r ls r.amount) cs := by
  intro t
  apply transfer ls cs r ord _ _ (b t)
  · intro l x _ wl _ past
    simp [flat,byTime] at wl ⊢
    exact le_trans past wl
  · intro _
    refine ⟨_,_,b (later t r.atTime),?_,?_,?_⟩
    · simp [allBy,byLater,selfTime]
    · intro s hs
      simp [allBy] at hs
      simp [allBy,byLater,hs]
    · funext x
      simp [value,extend,flat,eligible,key,Option.all,byLater]

theorem room (ls : Lines K) (cs : List (Row K)) (r : Row K) (w : Test K) (v : Row K → Bool)
    (b : Enough ls (r :: cs) w v) (yes : v r = true) (e : value w = fuel r) :
    r.amount ≤ sum (fuel r) ls := by
  unfold Enough at b
  rw [sum,e,show cost v r = r.amount by simp [cost,yes]] at b
  omega

theorem named_room (ls : Lines K) (cs : List (Row K)) (r : Row K) (k : K)
    (key : r.demand = some k) (b : Budget ls (r :: cs)) :
    r.amount ≤ sum (fuel r) ls := by
  apply room _ _ _ _ _ (b.1 k r.atTime)
  · simp [named,key,selfTime]
  · funext l
    by_cases h : l.demand = k
    · simp [one,value,fuel,eligible,key,Option.all,h]
    · simp [one,value,fuel,eligible,key,Option.all,h,Ne.symm h]

theorem pool_room (ls : Lines K) (cs : List (Row K)) (r : Row K)
    (key : r.demand = none) (b : Pool ls (r :: cs)) :
    r.amount ≤ sum (fuel r) ls := by
  apply room _ _ _ _ _ (b r.atTime)
  · simp [allBy,selfTime]
  · funext l
    simp [flat,value,fuel,eligible,key,Option.all]

end Obligations.Audit.CapitalReserve
