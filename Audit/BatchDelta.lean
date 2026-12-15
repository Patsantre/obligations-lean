import Audit.StageFresh

namespace Obligations.Audit.BatchDelta
open Setoff Discharge
open Surety (Moment)
open Damages (Issue)
variable {P : Type} [DecidableEq P]
variable (seen : Moment) (s : Stage P)

inductive Trace (base : List (Record String P)) (prior : List Match) :
    List (Record String P) → List Match → Prop where
  | start : Trace base prior base prior
  | add {rows ms} (before : Trace base prior rows ms) (m : Match) (key : String)
      (id : m.declaration = s.notice.id) (time : m.effective = s.effective)
      (decision : m.decision = s.decision) (positive : 0 < m.units) :
      Trace base prior
        (⟨s.notice.active.target,key,m.effective,.part m.activePart,.decided true seen,.setoff s.notice.id⟩ ::
         ⟨s.notice.passive.target,key,m.effective,.part m.passivePart,.decided true seen,.setoff s.notice.id⟩ :: rows)
        (m :: ms)

variable {base : Book String P}
def linked (w z : Working base seen) := Trace seen s w.book.records w.entries z.book.records z.entries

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
theorem postOrdered (ordered : Bool) (w z : Working base seen)
    (run : s.postWithOrder ordered w seen = .ok z) : linked seen s w z := by
  have ok : linked seen s w w := .start
  suffices safe : Safe (linked seen s w) (s.postWithOrder ordered w seen) from safe _ run
  simp only [Stage.postWithOrder,seq,branch,done,fail,ok,implies_true,true_and]
  intro _ _ _ a _ha p _hp xs hx ys hy
  repeat' first | apply And.intro | contradiction | intro
  all_goals
    rename_i packed h u _test
    refine PackingInvariant.packed (linked seen s w) _ _ _ _ _ _ _ _ ?_
      (PositiveParts.opened a _ _ _ xs hx) (PositiveParts.opened p _ _ _ ys hy) _ ok h
    intro state c t prior pos written
    suffices good : Safe (fun r => linked seen s w r.val) _ from good t written
    simp only [seq,done]
    intros
    unfold linked
    refine Trace.add prior ⟨s.notice.id,s.effective,s.decision,c.activeStart,c.passiveStart,c.units,
      (s.notice.passive.target.contract,s.notice.passive.target.duty)⟩ _ ?_ ?_ ?_ ?_
    · rfl
    · rfl
    · rfl
    · exact pos

theorem post (w z : Working base seen)
    (run : s.post w seen = .ok z) : linked seen s w z :=
  postOrdered seen s false w z run

def key (side : Bool) := if side then s.notice.active.target else s.notice.passive.target

def opened (w : Working base seen) (side : Bool) (u : Nat) :=
  ∃ c ys, w.book.history (key s side) s.decision seen = .ok c ∧
    c.openParts (if side then s.active else s.passive) s.decision seen = .ok ys ∧
    0 < CoverageMultiplicity.hits ys u

structure Increments (w z : Working base seen) : Prop where
  step : ∀ side u, let x := Match.unitCount w.entries side u
                   let y := Match.unitCount z.entries side u
                   x ≤ y ∧ y ≤ x+1 ∧ (x < y → opened seen s w side u)

private theorem delta (w z : Working base seen) (side : Bool) (u : Nat)
    (c : Delay.Case String P) (ys : List Subsidiary.Portion) (amount : Nat)
    (hist : w.book.history (key s side) s.decision seen = .ok c)
    (read : c.openParts (if side then s.active else s.passive) s.decision seen = .ok ys)
    (eq : Match.unitCount z.entries side u =
      Match.unitCount w.entries side u + prefixHits u amount ys) :
    let x := Match.unitCount w.entries side u
    let y := Match.unitCount z.entries side u
    x ≤ y ∧ y ≤ x+1 ∧ (x < y → opened seen s w side u) := by
  dsimp only
  have cap := (OpenPartsConsistency.open_parts_exact c _ _ _ .atEvent false ys read u).1
  change CoverageMultiplicity.hits ys u ≤ 1 at cap
  have bound := StageFresh.bound u amount ys
  exact ⟨by omega,by omega,fun lt => ⟨c,ys,hist,read,by omega⟩⟩

set_option maxHeartbeats 2000000 in
theorem increments (w z : Working base seen) (run : s.post w seen = .ok z) :
    Increments seen s w z := by
  suffices safe : Safe (Increments seen s w) (s.post w seen) from safe _ run
  have ok : Increments seen s w w := by constructor; intro side u; simp; omega
  simp only [Stage.post,Stage.postWithOrder,seq,branch,done,fail,ok,implies_true,true_and]
  intro _ _ _ a ha p hp xs hx ys hy
  repeat' first | apply And.intro | contradiction | intro
  all_goals
    rename_i packed _h _u _test
    constructor
    intro side u
    cases side
    · exact delta seen s w _ false u p ys _ hp hy (packed.property.2 false u)
    · exact delta seen s w _ true u a xs _ ha hx (packed.property.2 true u)

end Obligations.Audit.BatchDelta
