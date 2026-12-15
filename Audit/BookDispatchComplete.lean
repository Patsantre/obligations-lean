import Audit.BookDispatchMinimum
namespace Obligations.Audit.BookDispatch
open IndependentGuarantee IndependentGuarantee.Commencement
open Surety (Moment)
variable {K P : Type}

variable [DecidableEq K]
def pick (id : K) (q : Moment) (test : Entry K P → Bool) (x : Entry K P) :=
  x.verified && x.document = id && x.atTime.day ≤ q.day && test x

instance (a b : Moment) : Decidable (le a b) := by unfold le; infer_instance

def beforeCut (id : K) (q : Moment) (test : Entry K P → Bool) (x : Entry K P) :=
  x.verified && x.document = id && decide (le x.atTime q) && test x


theorem reached (a q : Moment) :
    (Stamp.exact a).reached (.atMoment q) = .ok (decide (le a q)) := by
  by_cases e : a.day = q.day <;> simp [Stamp.exact,Stamp.reached,When.day,e,le]

theorem filter_cut (id : K) (q : Moment) (test : Entry K P → Bool)
    (xs : List (Entry K P)) (t : Moment) :
    seen (beforeCut id q test) xs t ↔ seen (pick id q test) xs t ∧ le t q := by
  simp only [seen,pick,beforeCut,Bool.and_eq_true,decide_eq_true_eq]
  constructor
  · rintro ⟨x,h,⟨⟨a,b⟩,c⟩,rfl⟩
    exact ⟨⟨x,h,⟨⟨a,by unfold le at b; omega⟩,c⟩,rfl⟩,b⟩
  rintro ⟨⟨x,h,⟨⟨a,_⟩,c⟩,rfl⟩,b⟩
  exact ⟨x,h,⟨⟨a,b⟩,c⟩,rfl⟩

def finish (through : Option When) (q : When) (found : Option Moment) :
    Except Commencement.Issue (Option Moment) := do
  if let some t := found then
    let need := if (When.atMoment t).covers q then q else .atMoment t
    if !through.any (·.covers need) then throw .incomplete
    if ← (Stamp.exact t).reached q then return some t
  if !through.any (·.covers q) then throw .incomplete
  return none

theorem computed (h : History K P) (id : K) (q : Moment) (test : Entry K P → Bool) :
    h.first id (.atMoment q) test = finish h.completeThrough (.atMoment q)
      (scan (pick id q test) h.entries none) := rfl

theorem covers_iff (z : When) (t : Moment) :
    z.covers (.atMoment t) = true ↔
      t.day < z.day ∨ (t.day = z.day ∧ match z with
        | .endOfDay _ => True
        | .atMoment u => t.withinDay ≤ u.withinDay
        | .undatedOrder _ => False) := by
  cases z <;> simp [When.covers,When.day] <;> first | omega | split <;> omega

theorem earlier (z : When) (t q : Moment)
    (cov : z.covers (.atMoment q) = true)
    (w : (When.atMoment t).covers (.atMoment q) = false) :
    z.covers (.atMoment t) = true := by
  have neg : ¬ (When.atMoment t).covers (.atMoment q) = true := by simp [w]
  rw [covers_iff] at neg cov ⊢
  cases z <;> simp [When.day] at * <;> omega

theorem first_at (h : History K P) (id : K) (q : Moment) (test : Entry K P → Bool)
    (z : When) (full : h.completeThrough = some z) (cover : z.covers (.atMoment q) = true) :
    ∃ a, h.first id (.atMoment q) test = .ok a ∧
      earliest (seen (beforeCut id q test) h.entries) a := by
  have found : earliest (seen (pick id q test) h.entries)
      (scan (pick id q test) h.entries none) := by
    simpa using scan_min (pick id q test) h.entries (fun _ => False) none (by simp [earliest])
  rw [computed,full]
  cases e : scan (pick id q test) h.entries none with
  | none =>
    rw [e] at found
    refine ⟨none,?_,fun t z => found t ((filter_cut ..).mp z).1⟩
    simp [finish,Option.any,cover]; rfl
  | some t =>
    rw [e] at found
    obtain ⟨existsT,minT⟩ := found
    have step : finish (some z) (.atMoment q) (some t) =
        .ok (if le t q then some t else none) := by
      cases w : (When.atMoment t).covers (.atMoment q)
      · have ct := earlier z t q cover w
        by_cases b : le t q <;>
          simp [finish,w,Option.any,cover,ct,reached,b,bind,Except.bind,pure,Except.pure]
      by_cases b : le t q <;>
        simp [finish,w,Option.any,cover,reached,b,bind,Except.bind,pure,Except.pure]
    rw [step]
    by_cases b : le t q
    · rw [if_pos b]
      exact ⟨_,rfl,(filter_cut ..).mpr ⟨existsT,b⟩,fun u hu => minT u ((filter_cut ..).mp hu).1⟩
    rw [if_neg b]
    refine ⟨_,rfl,?_⟩
    intro u hu
    obtain ⟨m,l⟩ := (filter_cut ..).mp hu
    exact b (trans (minT u m) l)

end Obligations.Audit.BookDispatch
