import Audit.CreditMoneyEvidence

namespace Obligations.Audit.CreditMoneyOffset
open CreditMoneyEvidence CreditMoneyVersions CreditMoneyChanges BatchCounterSeries
open BatchCounterOrder BatchCounterTotals BatchCounterBands BatchPayments
open JournalDelta PortionPartitionConsistency CoverageMultiplicity
open BatchSetoffSeries (File Case)
open Subsidiary (Portion)
variable {P Q R I : Type} [DecidableEq P] {keys : I → Debt P}

theorem checked (f : File P Q R) (vs : List (Posting P)) (ok : acceptable f vs) (k : Debt P) :
    check (nominal f k) (slices k vs) = true := by
  by_cases m : k ∈ vs.map Posting.target
  · exact ok.2 k m
  have none : slices k vs = [] := by
    clear ok
    induction vs with
    | nil => rfl
    | cons v vs ih =>
      simp only [List.map_cons,List.mem_cons] at m
      rw [slices,if_neg (show v.target ≠ k from fun eq => m (.inl eq.symm))]
      exact ih (fun h => m (.inr h))
  rw [none]
  rfl

theorem limit (n : Nat) (ps : List Portion) (ok : check n ps = true)
    (u : Nat) (m : hit ps u = true) : u < n := by
  obtain ⟨p,h,yes⟩ := List.any_eq_true.mp m
  clear m
  have le : p.hi ≤ n := by
    induction ps with
    | nil => contradiction
    | cons q qs ih =>
      simp only [check,Bool.and_eq_true,decide_eq_true_eq] at ok
      rcases List.mem_cons.mp h with rfl|e
      · exact ok.1.1
      exact ih ok.2 e
  simp [Portion.has] at yes
  exact Nat.lt_of_lt_of_le yes.2 le

theorem stable (p : Nat → Bool) (n m : Nat) (left : ∀ u, p u = true → u < n)
    (right : ∀ u, p u = true → u < m) : tally n p = tally m p := by
  have extend (a b : Nat) (le : a ≤ b) (stop : ∀ u, p u = true → u < a) :
      tally b p = tally a p := by
    obtain ⟨k,rfl⟩ := Nat.exists_eq_add_of_le le
    clear le
    induction k with
    | zero => rfl
    | succ k ih =>
      have no : p (a+k) ≠ true := fun h => Nat.not_lt_of_ge (Nat.le_add_right ..) (stop _ h)
      unfold tally at ih ⊢
      rw [Nat.add_succ,unitSum,ih,Nat.zero_add,if_neg no,Nat.add_zero]
  exact (extend n (max n m) (Nat.le_max_left ..) left).symm.trans
    (extend m _ (Nat.le_max_right ..) right)

def missed (n : Nat) (x y : Version keys) (i : I) :=
  tally n fun u => hit (slices (keys i) y.frame.posts) u &&
    !hit (slices (keys i) x.frame.posts) u && !counted x y i u

private theorem pieces (n : Nat) (xs ys : List Portion) (p : Nat → Bool)
    (keep : ∀ u, hit xs u = true → hit ys u = true)
    (new : ∀ u, p u = true → hit xs u = false ∧ hit ys u = true) :
    net n xs + tally n p + tally n (fun u => hit ys u && !hit xs u && !p u) = net n ys := by
  simp only [net,covered_exact,Nat.sub_zero,tally,hit] at *
  induction n with
  | zero => rfl
  | succ n ih =>
    simp only [unitSum,Nat.zero_add] at ih ⊢
    have h := keep n
    have g := new n
    cases a : xs.any (·.has n) <;> cases b : ys.any (·.has n) <;> cases c : p n <;>
      simp only [a,b,c,Bool.and_true,Bool.and_false,Bool.not_false,Bool.not_true,if_true,
        Bool.false_eq_true,if_false,true_implies,and_true,and_false] at h g ⊢ <;>
      first | contradiction | omega

variable (f : File P Q R) (dir : Directory P) (a : Case P)
  (hs : List (Instruction P)) (vs : List (Posting P))

theorem monotone (valid : acceptable f vs) (x y : Version keys)
    (old : supported f dir a hs vs x) (new : supported f dir a hs vs y)
    (clock : x.frame.time.before y.frame.time = true) (i : I) :
    (∀ u, hit (slices (keys i) x.frame.posts) u = true →
      hit (slices (keys i) y.frame.posts) u = true) ∧
    (∀ u, counted x y i u = true → hit (slices (keys i) x.frame.posts) u = false ∧
      hit (slices (keys i) y.frame.posts) u = true) := by
  have keep (u) (h : hit (slices (keys i) x.frame.posts) u = true) :
      hit (slices (keys i) y.frame.posts) u = true := by
    obtain ⟨p,hp,e⟩ := List.any_eq_true.mp h
    rw [old.2.1] at hp
    obtain ⟨v,mv,key,proof⟩ := (CreditMoneyPosting.member ..).mp hp
    obtain ⟨m,le⟩ := (CreditMoneyPosting.visible _ _ _ _ _ _ valid.1 v).mp mv
    rw [new.2.1]
    refine List.any_eq_true.mpr ⟨p,(CreditMoneyPosting.member ..).mpr ⟨v,?_,key,proof⟩,e⟩
    apply (CreditMoneyPosting.visible _ _ _ _ _ _ valid.1 v).mpr
    simp [Surety.Moment.before] at clock
    exact ⟨m,by omega⟩
  have fresh (u) (h : counted x y i u = true) :
      hit (slices (keys i) x.frame.posts) u = false ∧
      hit (slices (keys i) y.frame.posts) u = true := by
    simp only [CreditMoneyEvidence.counted,Bool.and_eq_true] at h
    refine ⟨?_,h.2⟩
    cases e : hit (slices (keys i) x.frame.posts) u with
    | false => rfl
    | true =>
      rw [old.2.1] at e
      obtain ⟨p,hp,here⟩ := List.any_eq_true.mp e
      obtain ⟨v,mv,key,m,mm,rfl⟩ := (CreditMoneyPosting.member ..).mp hp
      have inside := (included f dir a hs vs x old i v mv key m mm).2
      have yes : hit (after x i).ended u = true := List.any_eq_true.mpr ⟨_,inside,here⟩
      have op := h.1.1.1
      simp [free,yes] at op
  exact ⟨keep,fresh⟩

theorem split (valid : acceptable f vs) (x y : Version keys)
    (old : supported f dir a hs vs x) (new : supported f dir a hs vs y)
    (clock : x.frame.time.before y.frame.time = true) (i : I) :
    charge (keys i) x.frame.posts + (change x y i).offset + missed (nominal f (keys i)) x y i =
      charge (keys i) y.frame.posts := by
  have early : acceptable f x.frame.posts := by
    rw [old.2.1]
    exact BatchCounterPrefix.verified _ _ _ valid
  have late : acceptable f y.frame.posts := by
    rw [new.2.1]
    exact BatchCounterPrefix.verified _ _ _ valid
  have lo := checked _ _ early (keys i)
  have hi := checked _ _ late (keys i)
  obtain ⟨keep,fresh⟩ := monotone f dir a hs vs valid x y old new clock i
  have eq := stable (counted x y i) (max (after x i).face (prior y i).face) (nominal f (keys i))
    (by
      intro u h
      simp only [CreditMoneyEvidence.counted,Bool.and_eq_true,decide_eq_true_eq] at h
      exact Nat.lt_of_lt_of_le h.1.2 (Nat.le_max_right ..))
    (fun u h => limit _ _ hi u (fresh u h).2)
  rw [(BatchCounterBands.balance _ _ _ (tagged _ _ _ _ _ early.1) lo).2.1,
      (BatchCounterBands.balance _ _ _ (tagged _ _ _ _ _ late.1) hi).2.1,tally_eq,eq]
  exact pieces _ _ _ _ keep fresh

end Obligations.Audit.CreditMoneyOffset
