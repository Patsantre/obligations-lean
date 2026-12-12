import Obligations.SubsidiaryClaim

namespace Obligations.Audit.PortionPartitionConsistency
open Subsidiary (Portion)

private def hits (f : α → Bool) : List α → Nat
  | [] => 0
  | x :: xs => (if f x then 1 else 0) + hits f xs

private theorem hits_append (f : α → Bool) (xs ys : List α) :
    hits f (xs ++ ys) = hits f xs + hits f ys := by
  induction xs with
  | nil => simp [hits]
  | cons x xs ih => simp [hits,ih,Nat.add_assoc]

private theorem hits_reverse (f : α → Bool) (xs : List α) : hits f xs.reverse = hits f xs := by
  induction xs with
  | nil => rfl
  | cons x xs ih => simp [List.reverse_cons,hits_append,hits,ih,Nat.add_comm]

private theorem zero_hits (x : Nat) (xs : List Nat) (notSeen : xs.elem x = false) :
    hits (· == x) xs = 0 := by
  induction xs with
  | nil => rfl
  | cons y ys ih =>
    by_cases h : x = y
    · simp [List.elem,h] at notSeen
    · simp [List.elem,h] at notSeen
      have neg := (beq_eq_false_iff_ne x y).mpr h
      simp [neg] at notSeen
      simp [hits,Ne.symm h,ih notSeen]

private theorem unique_points (xs : List Nat) (x : Nat) : hits (· == x) xs.eraseDups ≤ 1 := by
  have loop (rest acc : List Nat) (bound : hits (· == x) acc ≤ 1) :
      hits (· == x) (List.eraseDups.loop rest acc) ≤ 1 := by
    induction rest generalizing acc with
    | nil => simpa [List.eraseDups.loop,hits_reverse] using bound
    | cons y ys ih =>
      cases seen : acc.elem y <;> simp only [List.eraseDups.loop,seen]
      · apply ih
        by_cases h : y = x
        · subst y
          simp [hits,zero_hits x acc seen]
        · simpa [hits,h] using bound
      · exact ih acc bound
  exact loop xs [] (by simp [hits])

private def stop (x : Nat) (points : List Nat) (top : Nat) :=
  points.foldl (fun n y => if x < y then min n y else n) top

private theorem stop_le (x : Nat) (points : List Nat) (top : Nat) : stop x points top ≤ top := by
  induction points generalizing top with
  | nil => exact Nat.le_refl _
  | cons y ys ih =>
    change stop x ys _ ≤ top
    exact Nat.le_trans (ih _) (by dsimp only; split <;> omega)

private theorem next_boundary (x y : Nat) (points : List Nat) (top : Nat)
    (member : y ∈ points) (lt : x < y) : stop x points top ≤ y := by
  induction points generalizing top with
  | nil => cases member
  | cons z zs ih =>
    change stop x zs _ ≤ y
    rcases List.mem_cons.mp member with rfl | tail
    · exact Nat.le_trans (stop_le _ _ _) (by simpa [lt] using Nat.min_le_right top y)
    · exact ih _ tail

private def interval (points : List Nat) (top x : Nat) : Portion := ⟨x,stop x points top⟩

private theorem shared_start (points : List Nat) (top u x y : Nat) (hx : x ∈ points) (hy : y ∈ points)
    (left : (interval points top x).has u = true) (right : (interval points top y).has u = true) : x = y := by
  simp [interval,Portion.has] at left right
  by_cases small : x < y
  · have := next_boundary x y points top hy small
    omega
  · by_cases large : y < x
    · have := next_boundary y x points top hx large
      omega
    · omega

private def collect (points : List Nat) (top : Nat) (use : Nat → Bool) :
    List Nat → List Portion → List Portion
  | [],acc => acc
  | x :: xs,acc => collect points top use xs (if x < top && use x then interval points top x :: acc else acc)

private def endpoints (p : Portion) (cuts : List Portion) :=
  p.lo :: p.hi :: (cuts.bind (fun x => [x.lo,x.hi])).filter (fun x => p.lo < x && x < p.hi)

private theorem pieces_collect (p : Portion) (cuts : List Portion) (use : Nat → Bool) :
    let ps := (endpoints p cuts).eraseDups
    p.pieces cuts use = collect ps p.hi use ps [] := by
  let ps := (endpoints p cuts).eraseDups
  let step := fun (x : Nat) (acc : List Portion) => Id.run do
    if x < p.hi && use x then return ForInStep.yield (interval ps p.hi x :: acc)
    return ForInStep.yield acc
  have loop (xs : List Nat) (acc : List Portion) :
      List.forIn.loop (m := Id) step xs acc = collect ps p.hi use xs acc := by
    induction xs generalizing acc with
    | nil => rfl
    | cons x xs ih =>
      by_cases small : x < p.hi <;> cases on : use x <;>
        simpa [List.forIn.loop,step,collect,small,on,Id.run,pure,bind] using
          (ih (if decide (x < p.hi) && use x then interval ps p.hi x :: acc else acc))
  exact loop ps []

private def selected (ps : List Nat) (top u : Nat) (use : Nat → Bool) (x : Nat) :=
  (decide (x < top) && use x) && (interval ps top x).has u

private theorem collect_count (ps xs : List Nat) (top u : Nat) (use : Nat → Bool) (acc : List Portion) :
    hits (fun q => q.has u) (collect ps top use xs acc) =
      hits (fun q => q.has u) acc + hits (selected ps top u use) xs := by
  induction xs generalizing acc with
  | nil => simp [collect,hits]
  | cons x xs ih =>
    cases h : decide (x < top) && use x <;>
      simp [collect,selected,hits,h,ih] <;> omega

private theorem hits_mono (f g : α → Bool) (xs : List α)
    (imp : ∀ x ∈ xs, f x = true → g x = true) : hits f xs ≤ hits g xs := by
  induction xs with
  | nil => exact Nat.le_refl _
  | cons y ys ih =>
    have head := imp y (.head _)
    have tail := ih (fun x hx => imp x (List.mem_cons_of_mem _ hx))
    cases h : f y <;> cases k : g y <;> simp_all [hits] <;> omega

private theorem hits_witness (f : α → Bool) (xs : List α) (nonzero : 0 < hits f xs) :
    ∃ x ∈ xs, f x = true := by
  induction xs with
  | nil => simp [hits] at nonzero
  | cons x xs ih =>
    cases h : f x with
    | true => exact ⟨x,.head _,h⟩
    | false =>
      obtain ⟨y,mem,yes⟩ := ih (by simpa [hits,h] using nonzero)
      exact ⟨y,List.mem_cons_of_mem _ mem,yes⟩

private theorem hits_filter (f : α → Bool) (xs : List α) : hits f xs = (xs.filter f).length := by
  induction xs with
  | nil => rfl
  | cons x xs ih => cases h : f x <;> simp [hits,List.filter,h,ih,Nat.add_comm]

/-- Даже при повторных и пересекающихся входных границах одна единица
номинала учитывается не более чем одним элементом результата. -/
theorem one_piece_per_unit (p : Portion) (cuts : List Portion) (use : Nat → Bool) (u : Nat) :
    ((p.pieces cuts use).filter (·.has u)).length ≤ 1 := by
  rw [← hits_filter]
  let ps := (endpoints p cuts).eraseDups
  let f := selected ps p.hi u use
  rw [pieces_collect,collect_count]
  simp only [hits,Nat.zero_add]
  change hits f ps ≤ 1
  by_cases positive : 0 < hits f ps
  · obtain ⟨x,mem,yes⟩ := hits_witness _ _ positive
    have inside (y : Nat) (h : f y = true) : (interval ps p.hi y).has u = true := by
      cases e : (interval ps p.hi y).has u <;> simp_all [f,selected]
    have bound := hits_mono f (· == x) ps (fun y hy fy =>
      (beq_iff_eq _ _).mpr (shared_start ps p.hi u y x hy mem (inside y fy) (inside x yes)))
    exact Nat.le_trans bound (unique_points _ x)
  · omega

private theorem hits_positive (f : α → Bool) (x : α) (xs : List α) (mem : x ∈ xs) (yes : f x = true) :
    0 < hits f xs := by
  induction xs with
  | nil => cases mem
  | cons y ys ih =>
    rcases List.mem_cons.mp mem with rfl | tail
    · simp [hits,yes]; omega
    · have h := ih tail
      simp only [hits]
      omega

private theorem eq_of_hits (x : Nat) (xs : List Nat) (pos : 0 < hits (· == x) xs) : x ∈ xs := by
  obtain ⟨y,mem,h⟩ := hits_witness _ _ pos
  simpa [(beq_iff_eq _ _).mp h] using mem

private theorem erase_keeps (x : Nat) (xs : List Nat) (member : x ∈ xs) : x ∈ xs.eraseDups := by
  have loop (rest acc : List Nat) (h : x ∈ rest ∨ x ∈ acc) : x ∈ List.eraseDups.loop rest acc := by
    induction rest generalizing acc with
    | nil =>
      have mem : x ∈ acc := by simpa using h
      apply eq_of_hits
      simpa [List.eraseDups.loop,hits_reverse] using hits_positive (· == x) x acc mem (by simp)
    | cons y ys ih =>
      cases seen : acc.elem y <;> simp only [List.eraseDups.loop,seen]
      · apply ih
        simp only [List.mem_cons] at *
        rcases h with (hy | tail) | prior
        · exact .inr (.inl hy)
        · exact .inl tail
        · exact .inr (.inr prior)
      · apply ih
        rcases h with mem | prior
        · rcases List.mem_cons.mp mem with rfl | tail
          · right
            have elem_mem (v : Nat) (l : List Nat) (ok : l.elem v = true) : v ∈ l := by
              induction l with
              | nil => contradiction
              | cons k ks rec =>
                by_cases same : v = k
                · subst k; exact .head _
                · have ne := (beq_eq_false_iff_ne _ _).mpr same
                  exact List.mem_cons_of_mem _ (rec (by simpa [List.elem,ne] using ok))
            exact elem_mem _ _ seen
          · exact Or.inl tail
        · exact Or.inr prior
  exact loop xs [] (.inl member)

private def predecessor (u : Nat) : List Nat → Nat → Nat
  | [],best => best
  | y :: ys,best => predecessor u ys (if y ≤ u then max best y else best)

private theorem predecessor_spec (u : Nat) (xs : List Nat) (best : Nat) (init : best ≤ u) :
    let x := predecessor u xs best
    best ≤ x ∧ x ≤ u ∧ (x = best ∨ x ∈ xs) ∧ ∀ y ∈ xs, y ≤ u → y ≤ x := by
  induction xs generalizing best with
  | nil => simp [predecessor,init]
  | cons y ys ih =>
    let candidate := if y ≤ u then max best y else best
    have le : candidate ≤ u := by dsimp [candidate]; split <;> omega
    have lower : best ≤ candidate := by dsimp [candidate]; split <;> omega
    obtain ⟨floor,ceil,origin,bound⟩ := ih candidate le
    let x := predecessor u ys candidate
    change best ≤ x ∧ x ≤ u ∧ (x = best ∨ x ∈ y :: ys) ∧ ∀ z ∈ y :: ys, z ≤ u → z ≤ x
    refine ⟨Nat.le_trans lower floor,ceil,?_,?_⟩
    · rcases origin with eq | tail
      · change x = candidate at eq
        rw [eq,List.mem_cons]
        dsimp only [candidate]
        split <;> omega
      · exact .inr (List.mem_cons_of_mem _ tail)
    · intro z hz below
      rcases List.mem_cons.mp hz with rfl | tail
      · have lb : z ≤ candidate := by dsimp [candidate]; rw [if_pos below]; omega
        exact Nat.le_trans lb floor
      · exact bound _ tail below

private theorem stop_above (u x : Nat) (points : List Nat) (top : Nat) (upper : u < top)
    (last : ∀ y ∈ points, y ≤ u → y ≤ x) : u < stop x points top := by
  induction points generalizing top with
  | nil => exact upper
  | cons y ys ih =>
    apply ih
    · have := last y (.head _)
      dsimp only
      split <;> omega
    · exact fun z hz => last z (List.mem_cons_of_mem _ hz)

/-- При выборе всех участков ни одна единица внутри исходного диапазона
не теряется. Доказательство действует и при несортированных границах. -/
theorem full_partition (p : Portion) (cuts : List Portion) (u : Nat) (inside : p.lo ≤ u ∧ u < p.hi) :
    ((p.pieces cuts (fun _ => true)).filter (·.has u)).length = 1 := by
  rw [← hits_filter]
  have cap := one_piece_per_unit p cuts (fun _ => true) u
  rw [← hits_filter] at cap
  let ps := (endpoints p cuts).eraseDups
  obtain ⟨_,below,origin,last⟩ := predecessor_spec u ps p.lo inside.1
  let x := predecessor u ps p.lo
  have member : x ∈ ps := by
    rcases origin with h | mem
    · change x = p.lo at h
      rw [h]; exact erase_keeps _ _ (.head _)
    · exact mem
  have hi := stop_above u x ps p.hi inside.2 last
  have yes : selected ps p.hi u (fun _ => true) x = true := by
    have bound : x ≤ u := below
    simp [selected,interval,Portion.has,bound,hi,Nat.lt_of_le_of_lt bound inside.2]
  have positive := hits_positive _ _ _ member yes
  have pos : 0 < hits (fun q => q.has u) (p.pieces cuts (fun _ => true)) := by
    rw [pieces_collect,collect_count]
    simpa [hits,ps] using positive
  omega

private theorem inside_boundary (p q : Portion) (cuts : List Portion) (mem : q ∈ cuts)
    (v : Nat) (edge : v = q.lo ∨ v = q.hi) (bounds : p.lo < v ∧ v < p.hi) :
    v ∈ (endpoints p cuts).eraseDups := by
  apply erase_keeps
  apply List.mem_cons_of_mem
  apply List.mem_cons_of_mem
  apply List.mem_filter.mpr
  refine ⟨?_,by simp [bounds]⟩
  induction cuts with
  | nil => cases mem
  | cons r rs ih =>
    rcases List.mem_cons.mp mem with rfl | tail
    · rcases edge with rfl | rfl
      · exact .head _
      · exact .tail _ (.head _)
    · exact .tail _ (.tail _ (ih tail))

private theorem same_cover (p q : Portion) (cuts : List Portion) (u x : Nat) (mem : q ∈ cuts)
    (bounds : p.lo ≤ x ∧ x ≤ u ∧ u < p.hi)
    (last : ∀ y ∈ (endpoints p cuts).eraseDups, y ≤ u → y ≤ x) :
    q.has x = q.has u := by
  have limits (v : Nat) (edge : v = q.lo ∨ v = q.hi) (small : v ≤ u) : v ≤ x := by
    by_cases earlier : v ≤ p.lo
    · omega
    · exact last v (inside_boundary p q cuts mem v edge (by omega)) small
  have lo := limits q.lo (Or.inl rfl)
  have hi := limits q.hi (Or.inr rfl)
  unfold Portion.has
  by_cases a : q.lo ≤ x <;> by_cases b : x < q.hi <;> by_cases c : q.lo ≤ u <;>
    by_cases d : u < q.hi <;> simp [a,b,c,d] <;> omega

/-- Выбор участков, которым пользуется Portion.covered, даёт в каждой точке
точную принадлежность объединению исходных интервалов. -/
theorem union_membership (p : Portion) (cuts : List Portion) (u : Nat) (inside : p.lo ≤ u ∧ u < p.hi) :
    ((p.pieces cuts (fun x => cuts.any (·.has x))).filter (·.has u)).length =
      (if cuts.any (·.has u) then 1 else 0) := by
  let ps := (endpoints p cuts).eraseDups
  let x := predecessor u ps p.lo
  obtain ⟨floor,below,origin,last⟩ := predecessor_spec u ps p.lo inside.1
  have member : x ∈ ps := by
    rcases origin with eq | tail
    · change x = p.lo at eq
      rw [eq]; exact erase_keeps _ _ (.head _)
    · exact tail
  have hi := stop_above u x ps p.hi inside.2 last
  have eqAt (q : Portion) (qmem : q ∈ cuts) := same_cover p q cuts u x qmem ⟨floor,below,inside.2⟩ last
  have same : cuts.any (·.has x) = cuts.any (·.has u) := by
    cases a : cuts.any (·.has x) <;> cases b : cuts.any (·.has u) <;> try rfl
    · obtain ⟨q,m,h⟩ := List.any_eq_true.mp b
      have conflict : cuts.any (·.has x) = true := List.any_eq_true.mpr ⟨q,m,(eqAt q m).trans h⟩
      simp_all
    · obtain ⟨q,m,h⟩ := List.any_eq_true.mp a
      have conflict : cuts.any (·.has u) = true := List.any_eq_true.mpr ⟨q,m,(eqAt q m).symm.trans h⟩
      simp_all
  let use := fun v => cuts.any (·.has v)
  have cap := one_piece_per_unit p cuts use u
  rw [← hits_filter,pieces_collect,collect_count]
  rw [← hits_filter,pieces_collect,collect_count] at cap
  simp only [hits,Nat.zero_add] at cap ⊢
  change hits (selected ps p.hi u use) ps = _
  cases active : cuts.any (·.has u) with
  | true =>
    have on : use x = true := same.trans active
    have low : x ≤ u := below
    have yes : selected ps p.hi u use x = true := by
      simp [selected,interval,on,Portion.has,low,hi,Nat.lt_of_le_of_lt low inside.2]
    have positive := hits_positive _ _ _ member yes
    change hits (selected ps p.hi u use) ps ≤ 1 at cap
    change hits (selected ps p.hi u use) ps = 1
    omega
  | false =>
    apply Nat.eq_zero_of_not_pos
    intro positive
    obtain ⟨y,mem,h⟩ := hits_witness _ _ positive
    have atY : (interval ps p.hi y).has u = true := by
      cases val : (interval ps p.hi y).has u <;> simp_all [selected]
    have atX : (interval ps p.hi x).has u = true := by simp [interval,Portion.has,below,hi,x]
    have eq := shared_start ps p.hi u y x mem member atY atX
    have off : use x = false := same.trans active
    simp [selected,eq,off] at h

private def unitSum (f : Nat → Nat) (lo : Nat) : Nat → Nat
  | 0 => 0
  | n+1 => unitSum f lo n + f (lo+n)

private theorem unitSum_piece (q : Portion) (lo n : Nat) :
    unitSum (fun u => if q.has u then 1 else 0) lo n =
      min (lo+n) q.hi - max lo q.lo := by
  induction n with
  | zero => simp [unitSum]; omega
  | succ n ih =>
    rw [unitSum,ih]
    simp only [Portion.has,Bool.and_eq_true,decide_eq_true_eq]
    split <;> omega

private theorem unitSum_cons (q : Portion) (qs : List Portion) (lo n : Nat) :
    unitSum (fun u => hits (·.has u) (q :: qs)) lo n =
      unitSum (fun u => if q.has u then 1 else 0) lo n +
      unitSum (fun u => hits (·.has u) qs) lo n := by
  induction n with
  | zero => rfl
  | succ n ih => rw [unitSum,ih,unitSum,unitSum]; simp only [hits]; omega

private theorem erase_origin (x : Nat) (xs : List Nat) (mem : x ∈ xs.eraseDups) : x ∈ xs := by
  have loop (rest acc : List Nat) (h : x ∈ List.eraseDups.loop rest acc) : x ∈ rest ∨ x ∈ acc := by
    induction rest generalizing acc with
    | nil =>
      change x ∈ acc.reverse at h
      have positive := hits_positive (· == x) _ _ h (by simp)
      rw [hits_reverse] at positive
      obtain ⟨y,mem,eq⟩ := hits_witness _ _ positive
      have same : y = x := by simpa using eq
      exact Or.inr (same ▸ mem)
    | cons y ys ih =>
      cases seen : acc.elem y <;> simp only [List.eraseDups.loop,seen] at h
      · rcases ih _ h with tail | added
        · exact Or.inl (List.mem_cons_of_mem _ tail)
        · rcases List.mem_cons.mp added with eq | prior
          · exact Or.inl (List.mem_cons.mpr (Or.inl eq))
          · exact Or.inr prior
      · rcases ih _ h with tail | prior
        · exact Or.inl (List.mem_cons_of_mem _ tail)
        · exact Or.inr prior
  simpa using loop xs [] mem

theorem mem_eraseDups_iff (n : Nat) (xs : List Nat) : n ∈ xs.eraseDups ↔ n ∈ xs :=
  ⟨erase_origin n xs,erase_keeps n xs⟩


private theorem piece_origin (p : Portion) (cuts : List Portion) (use : Nat → Bool)
    (q : Portion) (mem : q ∈ p.pieces cuts use) : ∃ x ∈ (endpoints p cuts).eraseDups, x < p.hi ∧ q = interval (endpoints p cuts).eraseDups p.hi x := by
  let ps := (endpoints p cuts).eraseDups
  have hasOrigin (xs : List Nat) (acc : List Portion) (m : q ∈ collect ps p.hi use xs acc) :
      q ∈ acc ∨ ∃ x ∈ xs, x < p.hi ∧ q = interval ps p.hi x := by
    induction xs generalizing acc with
    | nil => exact Or.inl m
    | cons x xs ih =>
      simp only [collect] at m
      split at m
      · rename_i yes
        rcases ih _ m with added | ⟨y,hy,lt,eq⟩
        · rcases List.mem_cons.mp added with eq | old
          · exact Or.inr ⟨x,.head _,by simp at yes; exact yes.1,eq⟩
          · exact Or.inl old
        · exact Or.inr ⟨y,List.mem_cons_of_mem _ hy,lt,eq⟩
      · rcases ih _ m with old | ⟨y,hy,lt,eq⟩
        · exact Or.inl old
        · exact Or.inr ⟨y,List.mem_cons_of_mem _ hy,lt,eq⟩
  rw [pieces_collect] at mem
  exact (hasOrigin ps [] mem).resolve_left (by simp)

private theorem pieces_limits (p : Portion) (cuts : List Portion) (use : Nat → Bool)
    (q : Portion) (mem : q ∈ p.pieces cuts use) : p.lo ≤ q.lo ∧ q.hi ≤ p.hi := by
  obtain ⟨x,hx,lt,rfl⟩ := piece_origin p cuts use q mem
  refine ⟨?_, stop_le _ _ _⟩
  change p.lo ≤ x
  have origin := erase_origin x _ hx
  rcases List.mem_cons.mp origin with eq | rest
  · omega
  · rcases List.mem_cons.mp rest with eq | inner
    · omega
    · have hb := (List.mem_filter.mp inner).2
      simp at hb
      omega

theorem piece_start (p : Portion) (cuts : List Portion) (use : Nat → Bool)
    (q : Portion) (mem : q ∈ p.pieces cuts use) : p.lo ≤ q.lo ∧ q.lo < p.hi := by
  refine ⟨(pieces_limits p cuts use q mem).1,?_⟩
  obtain ⟨x,_,lt,rfl⟩ := piece_origin p cuts use q mem
  exact lt

/-- Любой участок разбиения, пересекающий исходный интервал по единице u,
целиком лежит в этом интервале. -/
theorem piece_inside_cut (p q edge : Portion) (cuts : List Portion) (use : Nat → Bool)
    (piece : q ∈ p.pieces cuts use) (cut : edge ∈ cuts) (u : Nat)
    (both : q.has u = true ∧ edge.has u = true) : edge.lo ≤ q.lo ∧ q.hi ≤ edge.hi := by
  have limits := pieces_limits p cuts use q piece
  obtain ⟨x,_,_,rfl⟩ := piece_origin p cuts use q piece
  let ps := (endpoints p cuts).eraseDups
  change p.lo ≤ x ∧ stop x ps p.hi ≤ p.hi at limits
  change edge.lo ≤ x ∧ stop x ps p.hi ≤ edge.hi
  simp [interval,Portion.has] at both
  have boundary (v : Nat) (endpt : v = edge.lo ∨ v = edge.hi) (after : x < v) (within : v < p.hi) :
      stop x ps p.hi ≤ v :=
    next_boundary _ _ _ _ (inside_boundary p edge cuts cut v endpt ⟨by omega,within⟩) after
  change (x ≤ u ∧ u < stop x ps p.hi) ∧ _ at both
  constructor
  · by_cases before : x < edge.lo
    · have h := boundary edge.lo (.inl rfl) before (by omega)
      omega
    · omega
  · by_cases past : edge.hi < p.hi
    · exact boundary edge.hi (.inr rfl) (by omega) past
    · omega

private theorem counted_exact (qs : List Portion) (p : Portion) (acc : Nat)
    (bounds : ∀ q ∈ qs, p.lo ≤ q.lo ∧ q.hi ≤ p.hi) :
    qs.foldl (fun a q => a+(q.hi-q.lo)) acc =
      acc + unitSum (fun u => hits (·.has u) qs) p.lo (p.hi-p.lo) := by
  induction qs generalizing acc with
  | nil =>
    have zero (n : Nat) : unitSum (fun _ => 0) p.lo n = 0 := by
      induction n with
      | zero => rfl
      | succ n ih => simp [unitSum,ih]
    simp [hits,zero]
  | cons q qs ih =>
    rw [List.foldl_cons,ih _ (fun x mem => bounds x (List.mem_cons_of_mem _ mem)),unitSum_cons,unitSum_piece]
    obtain ⟨_,_⟩ := bounds q (.head _)
    omega

private theorem unitSum_congr (f g : Nat → Nat) (lo n : Nat)
    (same : ∀ u, lo ≤ u → u < lo+n → f u = g u) : unitSum f lo n = unitSum g lo n := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [unitSum,unitSum,ih (fun u h k => same u h (by omega)),same (lo+n) (by omega) (by omega)]

private theorem covered_exact (p : Portion) (xs : List Portion) :
    p.covered xs = unitSum (fun u => if xs.any (·.has u) then 1 else 0) p.lo (p.hi-p.lo) := by
  unfold Portion.covered
  rw [counted_exact _ p 0 (pieces_limits p xs _),Nat.zero_add]
  apply unitSum_congr
  intro u low high
  rw [hits_filter]
  exact union_membership p xs u ⟨low,by omega⟩

theorem covered_single (p q : Portion) (ordered : p.lo ≤ p.hi) :
    p.covered [q] = min p.hi q.hi - max p.lo q.lo := by
  rw [covered_exact]
  simpa [List.any,Nat.add_sub_of_le ordered] using unitSum_piece q p.lo (p.hi-p.lo)

/-- Равенство покрытых единиц внутри данного участка даёт один вычет при
любом числе записей, любом порядке и любом разбиении на части. -/
theorem covered_ext (p : Portion) (xs ys : List Portion)
    (same : ∀ u, p.lo ≤ u → u < p.hi → xs.any (·.has u) = ys.any (·.has u)) :
    p.covered xs = p.covered ys := by
  rw [covered_exact,covered_exact]
  apply unitSum_congr
  intro u lo hi
  rw [same u lo (by omega)]

/-- Если прежние прекращения покрывают каждую единицу участка, вычет
в расчёте остатка погашает весь участок независимо от повторов и пересечений. -/
theorem full_cover_zero_remaining (p : Portion) (ended : List Portion)
    (all : ∀ u, p.lo ≤ u → u < p.hi → ended.any (·.has u) = true) :
    (p.hi-p.lo) - p.covered ended = 0 := by
  have complete (n : Nat) (hn : n ≤ p.hi-p.lo) :
      unitSum (fun u => if ended.any (·.has u) then 1 else 0) p.lo n = n := by
    induction n with
    | zero => rfl
    | succ n ih =>
      rw [unitSum,ih (by omega),all _ (by omega) (by omega)]
      rfl
  rw [covered_exact,complete _ (Nat.le_refl _),Nat.sub_self]

end Obligations.Audit.PortionPartitionConsistency
