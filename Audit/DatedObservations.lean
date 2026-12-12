import Obligations.SuretyExtinction

namespace Obligations.Audit.DatedObservations
open Surety (Moment)

def origin : Moment := ⟨0,0⟩

theorem le_trans {a b c : Moment} (ab : b.before a = false) (bc : c.before b = false) :
    c.before a = false := by simp [Moment.before] at *; omega

private theorem same_visibility {a b t : Moment} (ab : b.before a = false)
    (visible : b.before t = false → a.before t = false) : a.before t = b.before t := by
  cases h : b.before t with
  | false => exact visible h
  | true =>
    cases k : a.before t with
    | true => rfl
    | false => have bad := le_trans k ab; simp [h] at bad

/-- Перечень отметок может содержать повторы и идти в произвольном порядке. -/
theorem representative (dates : List Moment) (cut : Moment) :
    ∃ t ∈ origin :: dates, cut.before t = false ∧
      ∀ d ∈ dates, t.before d = cut.before d := by
  induction dates with
  | nil => exact ⟨origin,.head _,by simp [origin,Moment.before],by simp⟩
  | cons d ds ih =>
    obtain ⟨p,hp,past,agree⟩ := ih
    have old : p ∈ origin :: d :: ds := by
      rcases List.mem_cons.mp hp with rfl | mem
      · exact .head _
      · exact .tail _ (.tail _ mem)
    cases future : cut.before d with
    | true =>
      refine ⟨p,old,past,?_⟩
      intro x hx
      rcases List.mem_cons.mp hx with rfl | mem
      · exact same_visibility past (by simp [future])
      · exact agree _ mem
    | false =>
      cases later : p.before d with
      | false =>
        refine ⟨p,old,past,?_⟩
        intro x hx
        rcases List.mem_cons.mp hx with rfl | mem
        · exact later.trans future.symm
        · exact agree _ mem
      | true =>
        have pd : d.before p = false := by simp [Moment.before] at *; omega
        refine ⟨d,.tail _ (.head _),future,?_⟩
        intro x hx
        rcases List.mem_cons.mp hx with rfl | mem
        · rw [future]; simp [Moment.before]
        · exact same_visibility future (fun visible => le_trans ((agree _ mem).trans visible) pd)

/-- Достаточно проверить начало шкалы и отметки событий, если истинность
проверяемого условия зависит лишь от того, какие отметки уже достигнуты. -/
def check (dates : List Moment) (horizon : Moment) (test : Moment → Bool) : Bool :=
  (origin :: dates).all fun t => horizon.before t || test t

theorem check_iff (dates : List Moment) (horizon : Moment) (test : Moment → Bool)
    (stable : ∀ a b, (∀ d ∈ dates, a.before d = b.before d) → (test a = true ↔ test b = true)) :
    check dates horizon test = true ↔ ∀ cut, horizon.before cut = false → test cut = true := by
  simp only [check,List.all_eq_true]
  constructor
  · intro checks cut inside
    obtain ⟨t,mem,prior,same⟩ := representative dates cut
    have result := checks t mem
    rw [le_trans prior inside] at result
    exact (stable t cut same).mp result
  · intro all cut _
    cases future : horizon.before cut with
    | true => rfl
    | false => exact all cut future

private def earliest : List Moment → Option Moment
  | [] => none
  | x :: xs => match earliest xs with
    | none => some x
    | some t => some (if t.before x then t else x)

private theorem earliest_spec (xs : List Moment) :
    match earliest xs with
    | none => xs = []
    | some t => t ∈ xs ∧ ∀ x ∈ xs, x.before t = false := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    cases h : earliest xs with
    | none =>
      simp only [h] at ih
      subst xs
      simp [earliest,Moment.before]
    | some t =>
      simp only [h] at ih
      simp only [earliest,h]
      cases prior : t.before x with
      | true =>
        refine ⟨.tail _ ih.1,?_⟩
        intro y hy
        rcases List.mem_cons.mp hy with rfl | rest
        · simp [Moment.before] at *; omega
        · exact ih.2 _ rest
      | false =>
        refine ⟨.head _,?_⟩
        intro y hy
        rcases List.mem_cons.mp hy with rfl | rest
        · simp [Moment.before]
        · exact le_trans prior (ih.2 _ rest)

def firstFailure (dates : List Moment) (horizon : Moment) (test : Moment → Bool) :=
  earliest ((origin :: dates).filter fun t => !horizon.before t && !test t)

theorem firstFailure_spec (dates : List Moment) (horizon : Moment) (test : Moment → Bool)
    (stable : ∀ a b, (∀ d ∈ dates, a.before d = b.before d) → (test a = true ↔ test b = true)) :
    match firstFailure dates horizon test with
    | none => ∀ cut, horizon.before cut = false → test cut = true
    | some t => t ∈ origin :: dates ∧ horizon.before t = false ∧ test t = false ∧
        ∀ cut, horizon.before cut = false → test cut = false → cut.before t = false := by
  let failed := (origin :: dates).filter fun t => !horizon.before t && !test t
  have membership (t) : t ∈ failed ↔ t ∈ origin :: dates ∧ horizon.before t = false ∧ test t = false := by
    simp [failed,List.mem_filter,Bool.and_eq_true]
  have project (cut : Moment) (inTime : horizon.before cut = false) (bad : test cut = false) :
      ∃ t ∈ failed, cut.before t = false := by
    obtain ⟨t,mem,prior,same⟩ := representative dates cut
    have err : test t = false := by
      cases h : test t with
      | false => rfl
      | true => have passed := (stable t cut same).mp h; simp [bad] at passed
    exact ⟨t,(membership t).mpr ⟨mem,le_trans prior inTime,err⟩,prior⟩
  have spec := earliest_spec failed
  unfold firstFailure
  generalize he : earliest ((origin :: dates).filter fun t => !horizon.before t && !test t) = result
  change earliest failed = result at he
  cases result with
  | none =>
    simp only [he] at spec
    intro cut time
    cases bad : test cut with
    | true => rfl
    | false =>
      obtain ⟨t,mem,_⟩ := project cut time bad
      simp [spec] at mem
  | some t =>
    simp only [he] at spec
    obtain ⟨mem,time,bad⟩ := (membership t).mp spec.1
    refine ⟨mem,time,bad,?_⟩
    intro cut inside err
    obtain ⟨r,hr,prior⟩ := project cut inside err
    exact le_trans (spec.2 r hr) prior

end Obligations.Audit.DatedObservations
