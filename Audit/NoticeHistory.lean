import Audit.NoticeCalendar

namespace Obligations.Audit.NoticeHistory
open ClaimTransfer NoticeScenarios NoticeRestriction
open Surety (Moment)
variable {K P J : Type}
variable (through : Moment) (cut : J → Moment)

def Possible (t : Moment) (n m : Notice K P) :=
  if n.delivery = .unproved then
    m = {n with delivery := .notDelivered} ∨ ∃ d, d.before n.sent = false ∧
      t.before d = false ∧ m = {n with delivery := .received d}
  else m = n

private theorem next (t : Moment) (n : Notice K P) (ns ms : List (Notice K P)) :
    Completion t (n::ns) ms ↔ ∃ m rest, ms = m::rest ∧ Possible t n m ∧ Completion t ns rest := by
  constructor
  · intro h
    cases h with
    | fixed k r => exact ⟨_,_,rfl,by simp [Possible,k],r⟩
    | missing k r => exact ⟨_,_,rfl,by simp [Possible,k],r⟩
    | delivered k a b r =>
      exact ⟨_,_,rfl,by rw [Possible,if_pos k]; exact .inr ⟨_,a,b,rfl⟩,r⟩
  · rintro ⟨m,rest,rfl,good,r⟩
    unfold Possible at good
    split at good
    · rcases good with rfl|⟨d,a,b,rfl⟩
      · exact .missing (by assumption) r
      · exact .delivered (by assumption) a b r
    · subst m; exact .fixed (by assumption) r

private theorem one (n : Notice K P) (chosen : J → Notice K P)
    (bound : ∀ i, through.before (cut i) = false)
    (valid : ∀ i, Possible (cut i) n (chosen i))
    (same : ∀ i j, (cut j).before (cut i) = false → hide (cut i) n (chosen j) = chosen i) :
    ∃ m, Possible through n m ∧ ∀ i, hide (cut i) n m = chosen i := by
  by_cases unknown : n.delivery = .unproved
  · simp only [Possible,if_pos unknown] at valid ⊢
    by_cases got : ∃ i d, d.before n.sent = false ∧ (cut i).before d = false ∧
        chosen i = {n with delivery := .received d}
    · obtain ⟨i,d,lo,hi,seen⟩ := got
      refine ⟨chosen i,.inr ⟨d,lo,trans d (cut i) through hi (bound i),seen⟩,?_⟩
      intro j
      cases order : (cut i).before (cut j) with
      | false => exact same j i order
      | true =>
        have later : (cut j).before (cut i) = false := by
          simp [Moment.before] at order ⊢
          omega
        have matchAt := same i j later
        have dSeen : (hide (cut i) n (chosen j)).delivery = .received d := by rw [matchAt,seen]
        have held := persists (cut i) (cut j) n (chosen j) later d dSeen
        rw [same j j (by simp [Moment.before])] at held
        rcases valid j with none|⟨e,_,arrived,eq⟩
        · rw [none] at held; contradiction
        · rw [eq] at held
          cases held
          simp [seen,eq,hide,unknown,arrived]
    · refine ⟨_,.inl rfl,?_⟩
      intro i
      rcases valid i with miss|⟨d,r⟩
      · simp [hide,unknown,miss]
      · exact False.elim (got ⟨i,d,r⟩)
  · simp only [Possible,if_neg unknown] at valid ⊢
    exact ⟨n,rfl,fun i => by simp [hide,unknown,valid i]⟩

def Consistent (ns : List (Notice K P)) (views : J → List (Notice K P)) :=
  (∀ i, Completion (cut i) ns (views i)) ∧
    ∀ i j, (cut j).before (cut i) = false → restrict (cut i) ns (views j) = views i

theorem assemble (ns : List (Notice K P)) (views : J → List (Notice K P))
    (bound : ∀ i, through.before (cut i) = false) :
    Consistent cut ns views ↔
      ∃ last, Completion through ns last ∧ ∀ i, restrict (cut i) ns last = views i := by
  constructor
  · induction ns generalizing views with
    | nil =>
      intro ok
      refine ⟨[],.nil,fun i => ?_⟩
      have h := ok.1 i
      generalize views i = xs at h ⊢
      cases h
      rfl
    | cons n ns ih =>
      rintro ⟨valid,same⟩
      obtain ⟨head,r⟩ := Classical.axiomOfChoice fun i => (next _ _ _ _).mp (valid i)
      obtain ⟨tail,row⟩ := Classical.axiomOfChoice r
      have split (i j) (le : (cut j).before (cut i) = false) :
          hide (cut i) n (head j) = head i ∧ restrict (cut i) ns (tail j) = tail i := by
        have eq := same i j le
        rw [(row i).1,(row j).1,restrict] at eq
        exact List.cons.inj eq
      obtain ⟨m,allowed,h⟩ := one through cut n head bound (fun i => (row i).2.1)
        (fun i j le => (split i j le).1)
      obtain ⟨rest,w,g⟩ := ih tail ⟨fun i => (row i).2.2,fun i j le => (split i j le).2⟩
      exact ⟨m::rest,(next ..).mpr ⟨_,_,rfl,allowed,w⟩,
        fun i => by rw [restrict,h i,g i,(row i).1]⟩
  · rintro ⟨last,h,agree⟩
    obtain ⟨days,full⟩ := finite_support _ _ _ h
    refine ⟨fun i => ?_,fun i j le => ?_⟩
    · rw [← agree i]
      exact completion _ _ _ _ (projected (cut i) through days ns last full)
    · rw [← agree i,← agree j,compose _ _ _ _ le]

open NoticeCalendar NoticeCopies Consistency
variable {D I : Type} [DecidableEq D] [DecidableEq K] [DecidableEq P] [DecidableEq I]
variable (f : Case D K P I) (qs : J → Probe K P)

def Meets (i : J) (ns : List (Notice K P)) :=
  let a : Assessment (NoticeJudgment.History K P I) Unit :=
    ⟨⟨replaceLetters f.series ns,f.evidence⟩,(qs i).cut,f.through,()⟩
  NoticeJudgment.model.admissible a ∧
    ∃ o, Composition.Witness NoticeJudgment.model a o ∧ (qs i).accepts o = true

theorem common :
    (∃ views, Consistent (fun i => (qs i).cut) (letters f.copies) views ∧
      ∀ i, Meets f qs i (views i)) ↔
    ∃ last, Completion f.through (letters f.copies) last ∧ ∀ i, Fits f last (qs i) := by
  constructor
  · rintro ⟨views,ok,checks⟩
    obtain ⟨last,h,agree⟩ := (assemble f.through _ _ _ (fun i => (checks i).1.1)).mp ok
    refine ⟨last,h,fun i => ?_⟩
    have e := checks i
    rw [← agree i] at e
    exact e
  · rintro ⟨last,h,checks⟩
    refine ⟨fun i => current f last (qs i).cut,?_,checks⟩
    exact (assemble f.through _ _ _ (fun i => (checks i).1.1)).mpr ⟨last,h,fun _ => rfl⟩

theorem uniform_grid (clean : Clean f) :
    (∃ views, Consistent (fun i => (qs i).cut) (letters f.copies) views ∧
      ∀ i, Meets f qs i (views i)) ↔
    ∃ days : List Moment, ∀ js : List J,
      js.length ≤ (scenarios f.through days (letters f.copies)).length →
        ∃ xs last, search f days (js.map qs) = some xs ∧ last ∈ xs := by
  rw [common]
  constructor
  · rintro ⟨last,h,all⟩
    obtain ⟨days,r⟩ := finite_support _ _ _ h
    exact ⟨days,(bounded f days clean qs).mp ⟨last,r,all⟩⟩
  · rintro ⟨days,ok⟩
    obtain ⟨last,r,all⟩ := (bounded f days clean qs).mpr ok
    exact ⟨last,completion _ _ _ _ r,all⟩

end Obligations.Audit.NoticeHistory
