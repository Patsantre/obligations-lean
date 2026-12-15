import Audit.BookOrderMixedStagePosting
import Audit.BatchDelta
namespace Obligations.Audit.BookFill.Sales.Timed.OrderAudit.Timeline.Mixed
open Consistency Composition BookReadings BookChronology Identity Events Surety Origin
variable {P I J : Type} [DecidableEq P]
set_option maxRecDepth 8192
set_option maxHeartbeats 850000
namespace Proceedings
open Setoff SetoffOrderAgreement

variable (seen : Moment)
def reflects (s : Stage P) (m : Setoff.Match) :=
  m.declaration = s.notice.id ∧ m.effective = s.effective ∧ m.decision = s.decision ∧ 0 < m.units

theorem delta {s : Stage P} {rs ts : List (Discharge.Record String P)} {ms ns : List Setoff.Match}
    (h : BatchDelta.Trace seen s rs ms ts ns) (m : Setoff.Match) (mem : m ∈ ns) :
    m ∈ ms ∨ reflects s m := by
  induction h with
  | start => exact .inl mem
  | add _ x _ id time dec pos ih =>
    rcases List.mem_cons.mp mem with rfl|a
    · exact .inr ⟨id,time,dec,pos⟩
    exact ih a

variable {base : Discharge.Book String P}
abbrev Runner (base : Discharge.Book String P) (seen : Moment) :=
  Stages P → Working base seen → Except (Damages.Issue String) (Working base seen)

def Safe {S : Type} (inv : S → Prop) (run : Except (Damages.Issue String) S) :=
  ∀ x, run = .ok x → inv x

variable {S : Type} (inv : S → Prop)
theorem seq {A : Type} (a : Except (Damages.Issue String) A)
    (f : A → Except (Damages.Issue String) S) :
    Safe inv (a >>= f) ↔ ∀ x, a = .ok x → Safe inv (f x) := by
  cases a <;> simp [Safe,bind,Except.bind]

theorem branch (p : Prop) [Decidable p] (x y : Except (Damages.Issue String) S) :
    Safe inv (if p then x else y) ↔ (p → Safe inv x) ∧ (¬p → Safe inv y) := by
  split <;> simp_all

theorem done (x : S) : Safe inv (pure x) ↔ inv x := by
  simp [Safe,pure,Except.pure]

theorem fail (e : Damages.Issue String) : Safe inv (throw e) := by
  simp [Safe,throw,MonadExceptOf.throw]

set_option maxHeartbeats 2600000 in
theorem unknown_sameOrdered (ordered : Bool) (x : Stage P) (w u : Working base seen)
    (bad : x.permitted = none) (h : x.postWithOrder ordered w seen = .ok u) : w = u := by
  suffices safe : Safe (fun v => w = v) (x.postWithOrder ordered w seen) from safe _ h
  simp only [Stage.postWithOrder,seq,branch,done,fail,bad,Option.isNone,implies_true,true_and,
    if_true,not_true_eq_false,false_implies,and_true]
  repeat' first | apply And.intro | contradiction | intros | rfl

theorem unknown_same (x : Stage P) (w u : Working base seen)
    (bad : x.permitted = none) (h : x.post w seen = .ok u) : w = u :=
  unknown_sameOrdered seen false x w u bad h

theorem origin (go : Runner base seen)
    (nil : ∀ w, go [] w = .ok w)
    (cons : ∀ x xs w, go (x :: xs) w = (x.post w seen).bind (go xs))
    (xs : Stages P) (w z : Working base seen) (run : go xs w = .ok z)
    (m : Setoff.Match) (hit : m ∈ z.entries) :
    m ∈ w.entries ∨ ∃ s ∈ xs, reflects s m ∧ s.permitted ≠ none := by
  induction xs generalizing w with
  | nil =>
    rw [nil] at run
    exact .inl ((Except.ok.inj run).symm ▸ hit)
  | cons x xs ih =>
    rw [cons] at run
    cases e : x.post w seen with
    | error err => simp [e,Except.bind] at run
    | ok u =>
      simp only [e,Except.bind] at run
      rcases ih u run with old|⟨s,a,b⟩
      · rcases delta seen (BatchDelta.post seen x w u e) m old with prior|fresh
        · exact .inl prior
        by_cases bad : x.permitted = none
        · have eq := unknown_same seen x w u bad e
          subst u
          exact .inl old
        exact .inr ⟨x,.head _,fresh,bad⟩
      exact .inr ⟨s,.tail _ a,b⟩


private theorem fromRev {α : Type} (x : α) (xs : List α) (mem : x ∈ xs.reverse) : x ∈ xs := by
  have last (y : α) (ys : List α) (m : x ∈ ys ++ [y]) : x = y ∨ x ∈ ys := by
    induction ys with
    | nil => exact .inl (by simpa using m)
    | cons z zs ih =>
      rcases List.mem_cons.mp m with e | e
      · exact .inr (List.mem_cons.mpr (.inl e))
      exact (ih e).imp id (fun h => .tail _ h)
  induction xs with
  | nil => exact mem
  | cons y ys ih =>
    rw [List.reverse_cons] at mem
    exact List.mem_cons.mpr ((last y _ mem).imp id ih)


theorem matched (b : Discharge.Book String P) (ns : List (Setoff.Notice P)) (ys : Stages P)
    (out : Setoff.Result P) (run : replay b ns seen ys = .ok out)
    (m : Setoff.Match) (hit : m ∈ out.entries) :
    ∃ s ∈ ys, reflects s m ∧ s.permitted ≠ none := by
  let base := (sourceBook b (ns.eraseDups.map (·.id))).throughDate seen
  have work (go : Runner base seen) (w : Working base seen)
      (eq : (go ys w).map (fun v => {v.toResult with entries := v.entries.reverse}) = .ok out)
      (empty : w.entries = []) (nil : ∀ v, go [] v = .ok v)
      (cons : ∀ x xs v, go (x :: xs) v = (x.post v seen).bind (go xs)) :
      ∃ s ∈ ys, reflects s m ∧ s.permitted ≠ none := by
    cases e : go ys w with
    | error err => simp [e,Except.map] at eq
    | ok z =>
      simp only [e,Except.map,Except.ok.injEq] at eq
      subst out
      have mem : m ∈ z.entries := fromRev m _ hit
      exact (origin seen go nil cons ys w z e m mem).resolve_left (by simp [empty])
  unfold replay stageOrderRead at run
  exact work _ _ run rfl (fun _ => rfl) (fun _ _ _ => rfl)

def screened (s : Stage P) :=
  s.permitted = s.notice.permitted seen ∧ s.permitted ≠ some false ∧
  ∃ t, s.notice.delivered = some t ∧ seen.before t = false

private theorem loop {A : Type} (f : A → Stages P →
    Except (Damages.Issue String) (ForInStep (Stages P))) (xs : List A) (ys : Stages P)
    (start : ∀ s ∈ ys, screened seen s)
    (step : ∀ a acc, (∀ s ∈ acc, screened seen s) →
      ∃ next, f a acc = .ok (.yield next) ∧ ∀ s ∈ next, screened seen s) :
    Safe (fun zs => ∀ s ∈ zs, screened seen s) (List.forIn.loop f xs ys) := by
  induction xs generalizing ys with
  | nil => exact (done ..).mpr start
  | cons a xs ih =>
    obtain ⟨next,h,ok⟩ := step a ys start
    rw [List.forIn.loop,h]
    exact ih next ok

private theorem screening (n : Setoff.Notice P) (b : Discharge.Book String P) :
    Safe (fun zs => ∀ s ∈ zs, screened seen s) (n.stages b seen) := by
  unfold Setoff.Notice.stages
  cases hd : n.delivered <;> simp only [seq,branch,done,List.not_mem_nil,false_implies,
    implies_true,true_and]
  rename_i delivered
  intro check
  change ¬(seen.before delivered || n.limit == some 0 || n.permitted seen == some false) = true at check
  simp [Bool.or_eq_true] at check
  intros
  rename_i out h s m
  apply loop seen _ _ [] (by simp) _ out h s m
  intro t acc ok
  cases ht : seen.before t <;> simp only [ht,Bool.false_eq_true,if_false,if_true]
  · split
    · refine ⟨_,rfl,?_⟩
      intro s m
      rcases List.mem_cons.mp m with rfl | mem
      · refine ⟨rfl,?_,_,hd,?_⟩
        · exact check.2
        exact check.1.1
      exact ok _ mem
    exact ⟨_,rfl,ok⟩
  exact ⟨_,rfl,ok⟩


private theorem gather (b : Discharge.Book String P)
    (tail : List (Setoff.Notice P)) (acc xs : Stages P) (start : ∀ s ∈ acc, screened seen s)
    (run : List.forIn.loop (m := Except (Damages.Issue String)) (fun a out => do
      pure (.yield ((← a.stages b seen) ++ out))) tail acc = .ok xs) :
    ∀ s ∈ xs, screened seen s := by
  induction tail generalizing acc with
  | nil => cases run; exact start
  | cons a rest ih =>
    rw [List.forIn.loop] at run
    cases h : a.stages b seen with
    | error e => simp [h,bind,Except.bind] at run
    | ok ys =>
      simp only [h,bind,Except.bind,pure,Except.pure] at run
      apply ih (ys ++ acc) _ run
      have all := screening seen a b ys h
      clear run h
      induction ys with
      | nil => exact start
      | cons y ys smaller =>
        intro s m
        rcases List.mem_cons.mp m with rfl|u
        · exact all _ (.head _)
        exact smaller (fun z k => all z (.tail _ k)) s u

theorem screenedAll (b : Discharge.Book String P) (ns : List (Setoff.Notice P)) (xs : Stages P)
    (run : noticeStages b ns seen = .ok xs) : ∀ s ∈ xs, screened seen s := by
  simp only [noticeStages,collectStages] at run
  split at run
  · contradiction
  split at run
  · cases run; simp
  simp only [pure,Except.pure,bind,Except.bind] at run
  split at run
  · contradiction
  rename_i ys result
  cases run
  exact gather seen (sourceBook b (ns.eraseDups.map (·.id))) ns.eraseDups [] xs (by simp) result

def authorized (ns : List (Setoff.Notice P)) (ys : Stages P) (m : Setoff.Match) :=
  ∃ s ∈ ys, reflects s m ∧ s.notice ∈ ns ∧ s.notice.permitted seen = some true ∧
    seen.before m.effective = false ∧ SetoffStages.Bounds s ∧
    ∃ t, s.notice.delivered = some t ∧ seen.before t = false ∧
      m.decision = (if m.effective.before t then t else m.effective)

theorem approval (b : Discharge.Book String P) (ns : List (Setoff.Notice P)) {xs ys : Stages P}
    (read : noticeStages b ns seen = .ok xs) (ord : StageOrder (byDecision xs) ys)
    (out : Setoff.Result P) (run : replay b ns seen ys = .ok out) :
    ∀ m ∈ out.entries, authorized seen ns ys m := by
  intro m hit
  obtain ⟨s,h,tag,known⟩ := matched seen b ns ys out run m hit
  obtain ⟨mem,time,bounds,t,del,eq⟩ := sourced b ns seen read ord s h
  obtain ⟨permit,notFalse,u,release,early⟩ := screenedAll seen b ns xs read s
    (SetoffStages.source xs s ((order_mem ord s).mpr h))
  have same := Option.some.inj (del.symm.trans release)
  subst u
  refine ⟨s,h,tag,mem,?_,by rw [tag.2.1]; exact time,bounds,t,del,early,?_⟩
  · rw [← permit]
    cases p : s.permitted with
    | none => contradiction
    | some v => cases v <;> first | contradiction | rfl
  rw [tag.2.1,tag.2.2.1,eq]

end Proceedings

end Obligations.Audit.BookFill.Sales.Timed.OrderAudit.Timeline.Mixed
