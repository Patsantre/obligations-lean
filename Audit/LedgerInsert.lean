import Obligations.Discharge

namespace Obligations.Audit.LedgerInsert
open Discharge
open Surety (Moment)
open Subsidiary (Portion)
open Damages (Issue)
variable {P : Type} [DecidableEq P]
variable (ref : Damages.Ref String P) (t : Moment) (q : Portion)

def recorded (c : Delay.Case String P) :=
  ∃ e ∈ c.ends, e.ref = ref ∧ t.before e.when = false ∧
    e.established.atTime t = some true ∧ e.part = q

theorem inserted {c : Delay.Case String P} (s z : HistoryFrom c t)
    (id : String) (w : Moment) (p : Portion) (reason : Delay.EndReason) (yes : Option Bool)
    (same : s.val.schedule.ref = ref)
    (run : insertEnd s id w p reason yes = .ok z) :
    recorded ref t q z.val ↔ recorded ref t q s.val ∨
      (yes = some true ∧ t.before w = false ∧ p = q) := by
  constructor
  · rintro ⟨e,mem,hit⟩
    simp only [insertEnd,pure,Except.pure,bind,Except.bind,throw,MonadExceptOf.throw] at run
    repeat' first | split at run | contradiction | cases run
    all_goals first | exact .inl ⟨e,mem,hit⟩ | skip
    all_goals
      rcases List.mem_cons.mp mem with rfl | m
      · right
        have known := hit.2.2.1
        have h : (finding yes t).atTime t = some true := known
        have value : yes = some true := by
          cases yes <;> simp [finding,Option.elim,ClaimTransfer.Statutory.Evidence.atTime,
            Moment.before] at h ⊢
          assumption
        exact ⟨value,hit.2.1,hit.2.2.2⟩
      first | exact .inl ⟨e,m,hit⟩ | exact .inl ⟨e,(List.mem_filter.mp m).1,hit⟩
  · rintro (⟨e,mem,hit⟩|⟨rfl,time,rfl⟩)
    · simp only [insertEnd,pure,Except.pure,bind,Except.bind,throw,MonadExceptOf.throw] at run
      repeat' first | split at run | contradiction | cases run
      all_goals first | exact ⟨e,mem,hit⟩ | exact ⟨e,.tail _ mem,hit⟩ | skip
      refine ⟨e,.tail _ (List.mem_filter.mpr ⟨mem,?_⟩),hit⟩
      simp only [bne_iff_ne]
      intro eq
      subst e
      have known := hit.2.2.1
      simp_all
    · obtain ⟨e,m,r,_,a,b,_,ok⟩ := insertEnd_confirmed s z id w p reason run
      exact ⟨e,m,r.trans same,by rw [a]; exact time,ok,b⟩

theorem seq {A B : Type} (x : Except (Issue String) A) (f : A → Except (Issue String) B) (y : B) :
    (x >>= f) = .ok y ↔ ∃ z, x = .ok z ∧ f z = .ok y := by
  cases x <;> simp [bind,Except.bind]

theorem loop {A B : Type} (state : B → Prop) (add : A → Prop)
    (f : A → B → Except (Issue String) (ForInStep B)) (xs : List A) (s z : B)
    (step : ∀ a ∈ xs, ∀ b y, f a b = .ok y →
      ∃ c, y = .yield c ∧ (state c ↔ state b ∨ add a))
    (run : List.forIn.loop f xs s = .ok z) :
    state z ↔ state s ∨ ∃ a ∈ xs, add a := by
  induction xs generalizing s with
  | nil => cases run; simp
  | cons a xs ih =>
    rw [List.forIn.loop] at run
    obtain ⟨y,h,tail⟩ := (seq ..).mp run
    obtain ⟨c,rfl,eq⟩ := step a (.head _) s y h
    rw [ih c (fun u m => step u (.tail _ m)) tail,eq]
    simp [or_assoc]

end Obligations.Audit.LedgerInsert
