import Obligations.Setoff
import Audit.PublicActRegister

namespace Obligations.Audit.SetoffStages
open Setoff Discharge
open Surety (Moment)
open Damages (Issue)
variable {P : Type} [DecidableEq P]
variable (n : Notice P) (seen : Moment)

def Bounds (s : Stage P) :=
  ∀ p, s.notice.passive.extent = .part p → ∀ u, s.passive.has u = true → p.has u = true

def Sound (xs : List (Stage P)) :=
  ∀ s ∈ xs, s.notice = n ∧ seen.before s.effective = false ∧
    Bounds s ∧ ∃ t, s.notice.delivered = some t ∧ s.decision = (if s.effective.before t then t else s.effective)

private def Safe (run : Except (Issue String) (List (Stage P))) :=
  ∀ xs, run = .ok xs → Sound n seen xs

private theorem seq {A : Type} (a : Except (Issue String) A)
    (f : A → Except (Issue String) (List (Stage P))) :
    Safe n seen (a >>= f) ↔ ∀ x, a = .ok x → Safe n seen (f x) := by
  cases a <;> simp [Safe,bind,Except.bind]

private theorem branch (p : Prop) [Decidable p] (x y : Except (Issue String) (List (Stage P))) :
    Safe n seen (if p then x else y) ↔ (p → Safe n seen x) ∧ (¬p → Safe n seen y) := by
  split <;> simp_all

private theorem done (xs : List (Stage P)) : Safe n seen (pure xs) ↔ Sound n seen xs := by
  simp [Safe,pure,Except.pure]

private theorem loop {A : Type} (f : A → List (Stage P) →
    Except (Issue String) (ForInStep (List (Stage P)))) (xs : List A) (ys : List (Stage P))
    (start : Sound n seen ys)
    (step : ∀ a acc, Sound n seen acc → ∃ next, f a acc = .ok (.yield next) ∧ Sound n seen next) :
    Safe n seen (List.forIn.loop f xs ys) := by
  induction xs generalizing ys with
  | nil => exact (done ..).mpr start
  | cons a xs ih =>
    obtain ⟨next,h,ok⟩ := step a ys start
    rw [List.forIn.loop,h]
    exact ih next ok

theorem stages (b : Book String P) (holder : P) (xs : List (Stage P))
    (run : n.stages b seen holder = .ok xs) : Sound n seen xs := by
  suffices safe : Safe n seen (n.stages b seen holder) from safe _ run
  have empty : Sound n seen [] := by simp [Sound]
  unfold Notice.stages
  cases hd : n.delivered <;> simp only [seq,branch,done,empty,implies_true,true_and]
  intros
  rename_i scope hr _aa _a pp _b out h
  apply loop n seen _ _ [] empty _ out h
  intro t acc ok
  cases ht : seen.before t <;> simp only [ht, Bool.false_eq_true,if_false,if_true]
  · split
    · refine ⟨_,rfl,?_⟩
      intro s m
      rcases List.mem_cons.mp m with rfl | mem
      · refine ⟨rfl,ht,?_,_,hd,rfl⟩
        intro p part u hit
        change n.passive.extent = .part p at part
        rw [part] at hr
        simp only [Duty.range] at hr
        split at hr
        · contradiction
        cases Except.ok.inj hr
        let amount := pp.foldl (fun v e => if t.before e.when then v else v+e.amount) 0
        change (Subsidiary.Portion.mk scope.lo (max scope.lo (min scope.hi amount))).has u = true at hit
        simp [Subsidiary.Portion.has] at hit ⊢
        omega
      exact ok _ mem
    · exact ⟨_,rfl,ok⟩
  exact ⟨_,rfl,ok⟩

theorem source (xs : List (Stage P)) (s : Stage P) (mem : s ∈ byDecision xs) : s ∈ xs := by
  letI := Classical.typeDecidableEq (Stage P)
  let f := fun t => decide (t = s)
  have length := byDecision_count xs f
  have pos : 0 < ((byDecision xs).filter f).length := by
    have m : s ∈ (byDecision xs).filter f := List.mem_filter.mpr ⟨mem,by simp [f]⟩
    cases h : (byDecision xs).filter f <;> simp [h] at m ⊢
  rw [length] at pos
  cases h : xs.filter f with
  | nil => simp [h] at pos
  | cons y ys =>
    obtain ⟨m,e⟩ := List.mem_filter.mp (show y ∈ xs.filter f by rw [h]; exact .head _)
    have eq : y = s := of_decide_eq_true e
    exact eq ▸ m

variable (ns : List (Notice P))
def FromList (xs : List (Stage P)) :=
  ∀ s ∈ xs, s.notice ∈ ns ∧ seen.before s.effective = false ∧
    Bounds s ∧ ∃ t, s.notice.delivered = some t ∧ s.decision = (if s.effective.before t then t else s.effective)

private theorem gather (b : Book String P) (holder : Notice P → P)
    (tail : List (Notice P)) (sub : ∀ a ∈ tail, a ∈ ns)
    (acc xs : List (Stage P)) (start : FromList seen ns acc)
    (run : List.forIn.loop (m := Except (Issue String)) (fun a out => do
      pure (.yield ((← a.stages b seen (holder a)) ++ out))) tail acc = .ok xs) :
    FromList seen ns xs := by
  induction tail generalizing acc with
  | nil => cases run; exact start
  | cons a rest ih =>
    rw [List.forIn.loop] at run
    cases h : a.stages b seen (holder a) with
    | error e => simp [h,bind,Except.bind] at run
    | ok ys =>
      simp only [h,bind,Except.bind,pure,Except.pure] at run
      apply ih (fun z m => sub z (.tail _ m)) (ys ++ acc) _ run
      intro s m
      have cases' (zs : List (Stage P)) : s ∈ zs ++ acc → s ∈ zs ∨ s ∈ acc := by
        induction zs with
        | nil => simp
        | cons z zs ih =>
          intro u
          rcases List.mem_cons.mp u with rfl | v
          · exact .inl (.head _)
          exact (ih v).imp_left (List.Mem.tail _)
      rcases cases' ys m with first | last
      · obtain ⟨eq,ok⟩ := stages a seen _ _ _ h _ first
        exact ⟨eq.symm ▸ sub a (.head _),ok⟩
      exact start _ last

theorem raw (holder : Notice P → P) (b : Book String P) (xs : List (Stage P))
    (run : collectStages b ns holder seen = .ok xs) : FromList seen ns xs := by
  simp only [collectStages] at run
  split at run
  · contradiction
  split at run
  · cases run
    simp [FromList]
  simp only [pure,Except.pure,bind,Except.bind] at run
  split at run
  · contradiction
  rename_i ys result
  cases run
  exact gather seen ns (sourceBook b (ns.eraseDups.map (·.id))) holder
    ns.eraseDups (fun a m => (PublicActRegister.erase_members ..).mp m) [] xs (by simp [FromList]) result

theorem ordered (b : Book String P) (xs : List (Stage P))
    (run : noticeStages b ns seen = .ok xs) : FromList seen ns (byDecision xs) :=
  fun s m => raw seen ns (fun v => v.passive.target.creditor) b xs run s (source xs s m)

theorem single (b : Book String P) (xs : List (Stage P))
    (run : noticeStages b [n] seen = .ok xs) : Sound n seen (byDecision xs) := by
  simpa [Sound,FromList] using ordered seen [n] b xs run

theorem evaluated (b : Book String P) (out : Result P) (run : evaluate b ns seen = .ok out) :
    ∃ plan, Chronological plan ∧ FromList seen ns plan ∧ ReplayedInOrder b ns seen plan out := by
  obtain ⟨xs,h,chron,_,replay⟩ := evaluate_replays _ _ _ _ run
  exact ⟨_,chron,ordered seen ns b xs h,replay⟩

theorem assigned (b : Book String P) (holder : P) (out : Result P)
    (run : postAssigned b n holder seen = .ok out) :
    ∃ plan, Chronological plan ∧ Sound n seen plan ∧ ReplayedInOrder b [n] seen plan out := by
  obtain ⟨xs,h,chron,_,replay⟩ := postAssigned_replays _ _ _ _ _ run
  refine ⟨_,chron,?_,replay⟩
  intro s m
  simpa using raw seen [n] _ b xs h s (source xs s m)

theorem sameDay (xs : List (Stage P)) (ok : Sound n seen xs) (delivery : n.delivered = some seen)
    (s : Stage P) (m : s ∈ xs) : s.decision = seen := by
  obtain ⟨eq,h,_,t,d,decision⟩ := ok s m
  rw [eq,delivery] at d
  cases Option.some.inj d
  rw [decision]
  split
  · rfl
  rename_i back
  generalize s.effective = u at *
  cases seen
  cases u
  simp [Moment.before] at h back
  congr <;> omega

theorem nonempty {b : Book String P} {xs : List (Stage P)} {out : Result P}
    (plan : ReplayedInOrder b ns seen xs out) (posted : out.entries ≠ []) : xs ≠ [] := by
  intro eq
  subst xs
  have observed := plan.read Result.entries
  have empty : stageOrderRead b ns seen Result.entries [] = .ok [] := rfl
  exact posted (Except.ok.inj (observed.symm.trans empty))

end Obligations.Audit.SetoffStages
