import Audit.BookClaimSeriesTests
namespace Obligations.Audit.BookClaimScale
open PaymentAllocation BookClaimDivision BookClaimJournal
open PaymentDischargeConsistency (room credit_exists)
set_option maxHeartbeats 3000000
set_option maxRecDepth 8192

def scale (k : Nat) (a : Amounts) : Amounts := ⟨k*a.first,k*a.second⟩
def magnify (k : Nat) (r : Row) : Row := {r with money := {r.money with amount := k*r.money.amount}}
def enlarge (k : Nat) (x : Line) : Line := ⟨scale k x.share,k*x.spare⟩
def factor (a : Amounts) := if a.total = 0 then 1 else a.total

theorem positive (a : Amounts) : 0 < factor a := by unfold factor; split <;> omega

theorem capacity (k : Nat) (a : Amounts) (o : Order) :
    room o (scale k a) = k*room o a := by
  cases o with
  | only s => cases s <;> rfl
  | firstThen => simp [room,scale,Amounts.total,Nat.mul_add]
  | proportional => simp [room,scale,Amounts.total,Nat.mul_add]

theorem multiply (k a b : Nat) : k*a*(k*b) = k*(k*(a*b)) := by
  simp only [Nat.mul_assoc,Nat.mul_left_comm,Nat.mul_comm]

theorem representable (a : Amounts) (n : Nat) (o : Order) :
    let k := factor a
    PaymentConsistency.History.feasible ⟨scale k a,min (k*n) (room o (scale k a)),o⟩ := by
  intro k
  have e : (scale k a).total = k*a.total := by simp [scale,Amounts.total,Nat.mul_add]
  cases o with
  | only i =>
    cases i <;> simp [PaymentConsistency.History.feasible,room,Amounts.total] <;> omega
  | firstThen => exact ⟨Nat.min_le_right ..,trivial⟩
  | proportional =>
    refine ⟨Nat.min_le_right ..,?_⟩
    have div (v : Nat) (h : v ≤ a.total) : (scale k a).total ∣
        min (k*n) (scale k a).total * (k*v) := by
      rw [e,Nat.mul_min_mul_left,multiply]
      by_cases z : a.total = 0
      · rw [show v = 0 from by omega,Nat.mul_zero,Nat.mul_zero,Nat.mul_zero]
        exact Nat.dvd_zero _
      apply Nat.mul_dvd_mul_left
      rw [show a.total = k by simp [k,factor,z]]
      exact Nat.dvd_mul_right ..
    exact ⟨div a.first (by simp only [Amounts.total]; omega),
      div a.second (by simp only [Amounts.total]; omega)⟩

theorem next (a : Amounts) (r : Row) (ok : ∃ o, BookImpute.choose r.facts = .ok o) :
    ∃ x, step (scale (factor a) a) (magnify (factor a) r) = .ok x := by
  obtain ⟨o,h⟩ := ok
  obtain ⟨d,c,_⟩ := credit_exists _ _ _ (representable a r.money.amount o)
  exact ⟨_,(BookClaimDivision.exact ..).mpr
    (posting (scale (factor a) a) (magnify (factor a) r) o h d c).1⟩

theorem times (k : Nat) (a : Amounts) (r : Row) (x : Line) (h : lawful a r x) :
    lawful (scale k a) (magnify k r) (enlarge k x) := by
  obtain ⟨o,c,⟨u,v,eq,p⟩,bal⟩ := h
  have t (z : Amounts) : (scale k z).total = k*z.total := by
    simp [scale,Amounts.total,Nat.mul_add]
  refine ⟨o,c,⟨Nat.mul_le_mul_left k u,Nat.mul_le_mul_left k v,?_,?_⟩,?_⟩
  · change (scale k x.share).total = min (k*r.money.amount) (room o (scale k a))
    rw [t,eq,capacity,Nat.mul_min_mul_left]
  · simp only [enlarge,magnify,capacity,Nat.mul_min_mul_left]
    cases o with
    | only i => cases i <;> simp [scale] at p ⊢ <;> simp [p]
    | firstThen i => cases i <;> simp [scale] at p ⊢ <;> rw [p,Nat.mul_min_mul_left]
    | proportional =>
      change x.share.first * a.second = x.share.second * a.first at p
      simp only [scale,multiply,p]
  · change (scale k x.share).total + k*x.spare = k*r.money.amount
    rw [t,←Nat.mul_add,bal]

theorem scaleAfter (k : Nat) (a : Amounts) (x : Line) :
    after (scale k a) (enlarge k x) = scale k (after a x) := by
  simp [scale,enlarge,after,Nat.mul_sub_left_distrib]

theorem scaled (k : Nat) (a : Amounts) (rs : List Row) (xs : List Line) (h : follows a rs xs) :
    follows (scale k a) (rs.map (magnify k)) (xs.map (enlarge k)) := by
  induction rs generalizing a xs with
  | nil => cases xs <;> simp [follows] at *
  | cons r rs ih =>
    cases xs with
    | nil => simp [follows] at h
    | cons x xs =>
      rw [follows] at h
      simp only [List.map,follows,scaleAfter]
      exact ⟨times _ _ _ _ h.1,ih _ _ h.2⟩

theorem scaled_final (k : Nat) (a : Amounts) (xs : List Line) :
    final (scale k a) (xs.map (enlarge k)) = scale k (final a xs) := by
  induction xs generalizing a with
  | nil => rfl
  | cons x xs ih => simp only [List.map,final,scaleAfter,ih]

theorem compose (l k : Nat) (a : Amounts) :
    scale l (scale k a) = scale (l*k) a := by simp [scale,Nat.mul_assoc]

theorem twice (l k : Nat) (rs : List Row) :
    (rs.map (magnify k)).map (magnify l) = rs.map (magnify (l*k)) := by
  induction rs with
  | nil => rfl
  | cons r rs ih => simp only [List.map,ih,magnify,Nat.mul_assoc]

def known (rs : List Row) := ∀ r ∈ rs, ∃ o, BookImpute.choose r.facts = .ok o

def unitFor : Nat → Amounts → List Row → Nat
  | 0,_,_ => 1
  | _+1,_,[] => 1
  | n+1,a,r::rs =>
    let k := factor a
    match step (scale k a) (magnify k r) with
    | .error _ => 1
    | .ok x => unitFor n (after (scale k a) x) (rs.map (magnify k)) * k

def succeeds (a : Amounts) (rs : List Row) (k : Nat) :=
  0 < k ∧ ∃ xs, follows (scale k a) (rs.map (magnify k)) xs

theorem enough (n : Nat) (a : Amounts) (rs : List Row) (len : rs.length = n) (h : known rs) :
    succeeds a rs (unitFor n a rs) := by
  induction n generalizing a rs with
  | zero =>
    cases rs with
    | nil => exact ⟨Nat.zero_lt_succ _,[],trivial⟩
    | cons => simp at len
  | succ n ih =>
    cases rs with
    | nil => simp at len
    | cons r rs =>
      simp only [List.length_cons,Nat.succ.injEq] at len
      let k := factor a
      obtain ⟨x,hx⟩ := BookClaimScale.next a r (h r (by simp))
      have tail : known (rs.map (magnify k)) := by
        intro s hs
        obtain ⟨t,ht,rfl⟩ := List.mem_map.mp hs
        exact h t (by simp [ht])
      obtain ⟨pos,xs,hxs⟩ := ih (after (scale k a) x) _ (by simp [len]) tail
      let l := unitFor n (after (scale k a) x) (rs.map (magnify k))
      simp only [unitFor,hx]
      refine ⟨Nat.mul_pos pos (positive a),enlarge l x::xs,?_⟩
      rw [←compose,←twice]
      simp only [List.map,follows,scaleAfter]
      exact ⟨times l _ _ _ ((BookClaimDivision.exact ..).mp hx),hxs⟩

theorem necessary (k : Nat) (a : Amounts) (rs : List Row) (xs : List Line)
    (h : follows a (rs.map (magnify k)) xs) : known rs := by
  induction rs generalizing a xs with
  | nil => simp [known]
  | cons r rs ih =>
    cases xs with
    | nil => simp [follows] at h
    | cons x xs =>
      simp only [List.map,follows] at h
      obtain ⟨⟨o,c,_⟩,tail⟩ := h
      intro s hs
      rcases List.mem_cons.mp hs with h|h
      · subst s; exact ⟨o,c⟩
      exact ih _ _ tail s h

theorem complete (a : Amounts) (rs : List Row) :
    known rs ↔ succeeds a rs (unitFor rs.length a rs) := by
  refine ⟨enough _ _ _ rfl,?_⟩
  rintro ⟨_,xs,h⟩
  exact necessary _ _ _ _ h

theorem independent (k l : Nat) (a : Amounts) (rs : List Row) (xs ys : List Line)
    (h : follows (scale k a) (rs.map (magnify k)) xs)
    (g : follows (scale l a) (rs.map (magnify l)) ys) :
    xs.map (enlarge l) = ys.map (enlarge k) ∧
    scale l (final (scale k a) xs) = scale k (final (scale l a) ys) := by
  have u := scaled l _ _ _ h
  have v := scaled k _ _ _ g
  rw [compose,twice,Nat.mul_comm l k,←run_iff] at u
  rw [compose,twice,←run_iff] at v
  have eq := Except.ok.inj (u.symm.trans v)
  exact ⟨eq,by rw [←scaled_final,←scaled_final,eq,compose,compose,Nat.mul_comm l k]⟩

theorem stable (k l : Nat) (a : Amounts) (rs : List Row) (xs ys : List Line)
    (hk : 0 < k) (hl : 0 < l)
    (h : follows (scale k a) (rs.map (magnify k)) xs)
    (g : follows (scale l a) (rs.map (magnify l)) ys) :
    (final (scale k a) xs).first = 0 ↔ (final (scale l a) ys).first = 0 := by
  have eq := congrArg Amounts.first (independent k l a rs xs ys h g).2
  change l * (final (scale k a) xs).first = k * (final (scale l a) ys).first at eq
  simpa [Nat.mul_eq_zero,Nat.ne_of_gt hk,Nat.ne_of_gt hl] using
    (show l * (final (scale k a) xs).first = 0 ↔ k * (final (scale l a) ys).first = 0 by rw [eq])

end Obligations.Audit.BookClaimScale
