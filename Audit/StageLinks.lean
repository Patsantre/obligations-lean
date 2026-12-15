import Audit.PackingInvariant

namespace Obligations.Audit.StageLinks
open Setoff Discharge
open Surety (Moment)
open Damages (Issue)
variable {P : Type} [DecidableEq P]
variable (n : Notice P) (seen : Moment)

inductive Trace (base : List (Record String P)) :
    List (Record String P) → List Match → Prop where
  | start : Trace base base []
  | add {rows ms} (prior : Trace base rows ms) (m : Match) (key : String)
      (id : m.declaration = n.id) (time : seen.before m.effective = false)
      (decision : m.decision = seen) (positive : 0 < m.units) :
      Trace base
        (⟨n.active.target,key,m.effective,.part m.activePart,.decided true seen,.setoff n.id⟩ ::
         ⟨n.passive.target,key,m.effective,.part m.passivePart,.decided true seen,.setoff n.id⟩ :: rows)
        (m :: ms)

variable {base : Book String P}
def linked (w : Working base seen) := Trace n seen base.records w.book.records w.entries

private def Safe {S : Type} (inv : S → Prop) (run : Except (Issue String) S) :=
  ∀ x, run = .ok x → inv x

variable {S : Type} (inv : S → Prop)
private theorem seq {A : Type} (a : Except (Issue String) A)
    (f : A → Except (Issue String) S) :
    Safe inv (a >>= f) ↔ ∀ x, a = .ok x → Safe inv (f x) := by
  cases a <;> simp [Safe,bind,Except.bind]

private theorem branch (p : Prop) [Decidable p] (x y : Except (Issue String) S) :
    Safe inv (if p then x else y) ↔ (p → Safe inv x) ∧ (¬p → Safe inv y) := by
  split <;> simp_all

private theorem done (x : S) : Safe inv (pure x) ↔ inv x := by
  simp [Safe,pure,Except.pure]

private theorem fail (e : Issue String) : Safe inv (throw e) := by
  simp [Safe,throw,MonadExceptOf.throw]

set_option maxHeartbeats 2000000 in
theorem post (s : Stage P) (same : s.notice = n) (date : seen.before s.effective = false)
    (decision : s.decision = seen) (w z : Working base seen) (ok : linked n seen w)
    (run : s.post w seen = .ok z) : linked n seen z := by
  subst n
  suffices safe : Safe (linked s.notice seen) (s.post w seen) from safe _ run
  simp only [Stage.post,Stage.postWithOrder,seq,branch,done,fail,ok,implies_true,true_and]
  intro _ _ _ a _ha p _hp xs hx ys hy
  repeat' first | apply And.intro | contradiction | intro
  all_goals
    rename_i packed h u _test
    refine PackingInvariant.packed (linked s.notice seen) _ _ _ _ _ _ _ _ ?_
      (PositiveParts.opened a _ _ _ xs hx) (PositiveParts.opened p _ _ _ ys hy) _ ok h
    intro state c t prior pos written
    suffices good : Safe (fun r => linked s.notice seen r.val) _ from good t written
    simp only [seq,done]
    intros
    unfold linked
    refine Trace.add prior ⟨s.notice.id,s.effective,s.decision,c.activeStart,c.passiveStart,c.units,
      (s.notice.passive.target.contract,s.notice.passive.target.duty)⟩ _ ?_ ?_ ?_ ?_
    · rfl
    · exact date
    · exact decision
    · exact pos

theorem sequence (xs : List (Stage P)) (w z : Working base seen)
    (all : ∀ s ∈ xs, s.notice = n ∧ seen.before s.effective = false ∧ s.decision = seen)
    (ok : linked n seen w) (run : PostedInSequence seen xs w z) : linked n seen z := by
  induction xs generalizing w with
  | nil => cases run; exact ok
  | cons s xs ih =>
    obtain ⟨eq,date,decision⟩ := all s (.head _)
    obtain ⟨next,h,_,tail⟩ := run
    exact ih next (fun a m => all a (.tail _ m)) (post n seen s eq date decision w next ok h) tail

theorem replay (xs : List (Stage P)) (b : Book String P) (o : Result P)
    (all : ∀ s ∈ xs, s.notice = n ∧ seen.before s.effective = false ∧ s.decision = seen)
    (run : ReplayedInOrder b [n] seen xs o) :
    Trace n seen (sourceBook b [n.id]).records o.book.records o.entries.reverse := by
  obtain ⟨last,h,rfl⟩ := run
  have t := sequence n seen xs _ last all (by exact .start) h
  change Trace n seen (sourceBook b ([n].eraseDups.map (·.id))).records last.book.records last.entries at t
  change Trace n seen _ last.book.records last.entries.reverse.reverse
  simpa [List.eraseDups,List.eraseDups.loop] using t

def Verified (s : Stage P) (b : Book String P) :=
  ∃ c v, b.history s.notice.passive.target s.decision seen = .ok c ∧
    c.position s.passive s.decision seen = .ok v

private theorem checks (s : Stage P) (b : Book String P) (a p intended : Nat)
    (test : (do
      for (target,part,before) in [(s.notice.active.target,s.active,a),
          (s.notice.passive.target,s.passive,p)] do
        let history ← b.history target s.decision seen
        let after ← history.position part s.decision seen
        if after.outstanding+intended != before then throw .chronology
      : Except (Issue String) PUnit) = .ok ⟨⟩) :
    Verified seen s b := by
  simp only [ForIn.forIn,List.forIn,List.forIn.loop,bind,Except.bind,pure,Except.pure] at test
  cases first : b.history s.notice.active.target s.decision seen with
  | error => simp [first] at test
  | ok x =>
    cases second : x.position s.active s.decision seen with
    | error => simp [first,second] at test
    | ok y =>
      by_cases eq : y.outstanding+intended = a <;> simp [first,second,eq] at test
      cases h : b.history s.notice.passive.target s.decision seen with
      | error => simp [h] at test
      | ok c =>
        cases k : c.position s.passive s.decision seen with
        | error => simp [h,k] at test
        | ok v => exact ⟨c,v,h,k⟩

def Growth (s : Stage P) (w z : Working base seen) :=
  z = w ∨ ∃ c ys limit,
    w.book.history s.notice.passive.target s.decision seen = .ok c ∧
    c.openParts s.passive s.decision seen = .ok ys ∧
    Verified seen s z.book ∧
    ∀ u, Match.unitCount z.entries false u = Match.unitCount w.entries false u + prefixHits u limit ys

set_option maxHeartbeats 2000000 in
theorem growth (s : Stage P) (w z : Working base seen) (run : s.post w seen = .ok z) :
    Growth seen s w z := by
  suffices safe : Safe (Growth seen s w) (s.post w seen) from safe _ run
  have ok : Growth seen s w w := .inl rfl
  simp only [Stage.post,Stage.postWithOrder,seq,branch,done,fail,ok,implies_true,true_and]
  intro _ _ _ a _ha p hp xs _hx ys hy
  repeat' first | apply And.intro | contradiction | intro
  all_goals
    rename_i packed _h u test
    refine .inr ⟨p,ys,_,hp,hy,?_,packed.property.2 false⟩
    cases u
    exact checks seen s packed.val.book (portionUnits xs) (portionUnits ys)
      (availableAmount s.notice.limit (w.applied s.notice.id) xs ys) (by
        simp only [bind,Except.bind,pure,Except.pure] at test ⊢
        rw [test])
end Obligations.Audit.StageLinks
