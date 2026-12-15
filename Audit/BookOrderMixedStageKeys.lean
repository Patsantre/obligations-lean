import Audit.BookOrderMixedStageDates
namespace Obligations.Audit.BookFill.Sales.Timed.OrderAudit.Timeline.Mixed
open Consistency Composition BookReadings BookChronology Identity Events Surety Origin
variable {P I J : Type} [DecidableEq P]
set_option maxRecDepth 8192
set_option maxHeartbeats 850000
namespace Proceedings
open Setoff SetoffOrderAgreement

def tag (id : String) (t : Moment) (x : Stage P) :=
  x.notice.id == id && onDay t x

theorem singleTag (id : String) (t seen : Moment) (b : Discharge.Book String P) (n : Setoff.Notice P)
    (xs : Stages P) (read : n.stages b seen = .ok xs) :
    count (tag id t) xs ≤ if n.id == id then 1 else 0 := by
  have src : ∀ s ∈ xs, s.notice = n :=
    fun s m => (SetoffStages.stages n seen b _ xs read s m).1
  have eq (ys : Stages P) (h : ∀ s ∈ ys, s.notice = n) :
      count (tag id t) ys = if n.id == id then count (onDay t) ys else 0 := by
    induction ys with
    | nil => simp [count]
    | cons x ys ih =>
      rw [count_cons,ih (fun s m => h s (.tail _ m)),count_cons,tag,h x (.head _)]
      cases n.id == id <;> simp
  rw [eq xs src]
  split
  · exact uniqueDate t seen b n xs read
  exact Nat.le_refl _

private theorem gather (id : String) (t seen : Moment) (b : Discharge.Book String P)
    (tail : List (Setoff.Notice P)) (acc xs : Stages P)
    (run : List.forIn.loop (m := Except (Damages.Issue String)) (fun a out => do
      pure (.yield ((← a.stages b seen) ++ out))) tail acc = .ok xs) :
    count (tag id t) xs ≤ count (· == id) (tail.map (·.id)) + count (tag id t) acc := by
  induction tail generalizing acc with
  | nil => cases run; simp [count]
  | cons a rest ih =>
    rw [List.forIn.loop] at run
    cases h : a.stages b seen with
    | error e => simp [h,bind,Except.bind] at run
    | ok ys =>
      simp only [h,bind,Except.bind,pure,Except.pure] at run
      have le := ih (ys ++ acc) run
      rw [count_append] at le
      rw [List.map_cons,count_cons]
      have one := singleTag id t seen b a ys h
      omega

private theorem missing {A : Type} (p : A → Bool) (xs : List A) (h : xs.find? p = none)
    (x : A) (m : x ∈ xs) : p x = false := by
  induction xs with
  | nil => contradiction
  | cons y ys ih =>
    cases e : p y with
    | true => simp [List.find?,e] at h
    | false =>
      rcases List.mem_cons.mp m with rfl | rest
      · exact e
      exact ih (by simpa [List.find?,e] using h) rest

theorem rawBound (seen : Moment) (b : Discharge.Book String P) (ns : List (Setoff.Notice P))
    (xs : Stages P) (plan : noticeStages b ns seen = .ok xs) (n : Setoff.Notice P) (m : n ∈ ns)
    (t : Moment) : count (tag n.id t) xs ≤ 1 := by
  simp only [noticeStages,collectStages] at plan
  split at plan
  · contradiction
  rename_i h
  have check : ns.eraseDups.find? (fun a =>
      ((ns.eraseDups.map (·.id)).filter (· == a.id)).length > 1) = none := by
    cases e : ns.eraseDups.find? (fun a =>
      ((ns.eraseDups.map (·.id)).filter (· == a.id)).length > 1)
    · rfl
    exact False.elim (h _ e)
  have no := missing _ _ check n ((PublicActRegister.erase_members ..).mpr m)
  have le : count (· == n.id) (ns.eraseDups.map (·.id)) ≤ 1 := by simpa [count] using no
  split at plan
  · cases plan; exact Nat.zero_le _
  simp only [pure,Except.pure,bind,Except.bind] at plan
  split at plan
  · contradiction
  rename_i ys result
  cases plan
  have bound := gather n.id t seen (sourceBook b (ns.eraseDups.map (·.id))) ns.eraseDups [] xs result
  exact Nat.le_trans bound le


def fresh : Stages P → Prop
  | [] => True
  | x :: xs => (∀ y ∈ xs, event y ≠ event x) ∧ fresh xs

theorem different (xs : Stages P) (limit : ∀ s ∈ xs, count (tag s.notice.id s.effective) xs ≤ 1) :
    fresh xs := by
  induction xs with
  | nil => trivial
  | cons x xs ih =>
    constructor
    · intro y m eq
      obtain ⟨_,id,t⟩ := (decision_exact ..).mp eq
      have many := positive (tag x.notice.id x.effective) xs y m (by simp [tag,id,onDay,t])
      have one := limit x (.head _)
      rw [count_cons,if_pos (show tag x.notice.id x.effective x = true by simp [tag,onDay])] at one
      omega
    apply ih
    intro s m
    have le := limit s (.tail _ m)
    rw [count_cons] at le
    omega

theorem freshOrder (seen : Moment) (b : Discharge.Book String P) (ns : List (Setoff.Notice P))
    {xs ys : Stages P} (plan : noticeStages b ns seen = .ok xs) (ord : StageOrder (byDecision xs) ys) :
    fresh ys := by
  apply different
  intro s m
  have n := (sourced b ns seen plan ord s m).1
  have bound := rawBound seen b ns xs plan s.notice n s.effective
  have eq (zs : Stages P) : count (tag s.notice.id s.effective) zs =
      count (onDay s.effective) (zs.filter (fun z => z.notice.id == s.notice.id)) := by
    induction zs with
    | nil => rfl
    | cons z zs ih =>
      rw [count_cons,tag,ih,List.filter_cons]
      cases z.notice.id == s.notice.id <;> simp [count_cons]
  unfold count at bound
  rw [← byDecision_count xs (tag s.notice.id s.effective)] at bound
  rw [eq,← (order_preserves_stages ord).2,← eq]
  exact bound

end Proceedings

end Obligations.Audit.BookFill.Sales.Timed.OrderAudit.Timeline.Mixed
