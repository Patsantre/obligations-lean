import Obligations.TransferredDefences

namespace Obligations.Audit.DefenceNoticeCompletion
open Surety (Moment)
open ClaimTransfer Defences

def Completion (certain possible kept lost xs : List Moment) :=
  (∀ d ∈ certain, d ∈ xs) ∧ (∀ d ∈ xs, d ∈ possible) ∧
  (∀ g ∈ kept, survives g (firstNotice xs) = true) ∧
  (∀ g ∈ lost, survives g (firstNotice xs) = false)

def availableDates (possible kept : List Moment) :=
  possible.filter (fun d => kept.all (fun g => !d.before g))

/-- Даты оснований разделены по проверяемому исходу возражения. -/
def compatibleDates (certain possible kept lost : List Moment) : Bool :=
  let allowed := fun d : Moment => kept.all (fun g => !d.before g)
  let available := possible.filter allowed
  certain.all (fun d => decide (d ∈ possible) && allowed d) &&
    lost.all (fun g => available.any (fun d => d.before g))

theorem maximal_exact (certain possible kept lost : List Moment) :
    compatibleDates certain possible kept lost = true ↔
      Completion certain possible kept lost (availableDates possible kept) := by
  let allowed := fun d : Moment => kept.all (fun g => !d.before g)
  let available := possible.filter allowed
  have membership (d : Moment) : d ∈ available ↔ d ∈ possible ∧ ∀ g ∈ kept, d.before g = false := by
    simp [available,allowed,List.mem_filter,List.all_eq_true]
  have negative (g : Moment) (xs : List Moment) :
      survives g (firstNotice xs) = false ↔ ∃ d ∈ xs, d.before g = true := by
    cases flag : survives g (firstNotice xs) with
    | false =>
      simp only [true_iff]
      apply Classical.byContradiction
      intro none
      have pos := (survivesFirstNotice g xs).mpr (fun d hd => by
        cases h : d.before g <;> first | rfl | exact False.elim (none ⟨d,hd,h⟩))
      simp [flag] at pos
    | true =>
      simp only [Bool.true_eq_false,false_iff]
      rintro ⟨d,hd,early⟩
      have late := (survivesFirstNotice g xs).mp flag d hd
      simp [early] at late
  change (certain.all (fun d => decide (d ∈ possible) && allowed d) &&
    lost.all (fun g => available.any (fun d => d.before g))) = true ↔ _
  simp only [Bool.and_eq_true,List.all_eq_true,List.any_eq_true]
  constructor
  · rintro ⟨required,rejected⟩
    refine ⟨?_,fun d hd => ((membership d).mp hd).1,?_,?_⟩
    · intro d hd
      obtain ⟨inside,ok⟩ := required d hd
      exact List.mem_filter.mpr ⟨by simpa using inside,ok⟩
    · intro g hg
      exact (survivesFirstNotice ..).mpr (fun d hd => ((membership d).mp hd).2 g hg)
    · intro g hg
      exact (negative ..).mpr (rejected g hg)
  · rintro ⟨required,_,_,lostAll⟩
    constructor
    · intro d hd
      have entry := List.mem_filter.mp (required d hd)
      exact ⟨by simpa using entry.1,entry.2⟩
    · intro g hg
      obtain ⟨d,hd,early⟩ := (negative ..).mp (lostAll g hg)
      exact ⟨d,hd,early⟩

theorem contained (h : Completion certain possible kept lost xs) :
    ∀ d ∈ xs, d ∈ availableDates possible kept := by
  intro d hd
  simp only [availableDates,List.mem_filter,List.all_eq_true,Bool.not_eq_true]
  exact ⟨h.2.1 d hd,fun g hg => by simpa using (survivesFirstNotice ..).mp (h.2.2.1 g hg) d hd⟩

theorem compatible_exact (certain possible kept lost : List Moment) :
    compatibleDates certain possible kept lost = true ↔ ∃ completion : List Moment,
      (∀ d ∈ certain, d ∈ completion) ∧ (∀ d ∈ completion, d ∈ possible) ∧
      (∀ g ∈ kept, survives g (firstNotice completion) = true) ∧
      (∀ g ∈ lost, survives g (firstNotice completion) = false) := by
  constructor
  · intro ok
    exact ⟨_,(maximal_exact ..).mp ok⟩
  · rintro ⟨xs,h⟩
    have proof : Completion certain possible kept lost xs := h
    let largest := availableDates possible kept
    apply (maximal_exact ..).mpr
    refine ⟨fun d hd => contained proof d (h.1 d hd),fun d hd => (List.mem_filter.mp hd).1,?_,?_⟩
    · intro g hg
      exact (survivesFirstNotice ..).mpr (fun d hd => by
        have allowed := (List.mem_filter.mp hd).2
        simpa using (List.all_eq_true.mp allowed g hg))
    · intro g hg
      cases val : survives g (firstNotice largest) with
      | false => rfl
      | true =>
        have yes := (survivesFirstNotice ..).mpr (fun d hd =>
          (survivesFirstNotice g largest).mp val d (contained proof d hd))
        exact False.elim (Bool.noConfusion (yes.symm.trans (h.2.2.2 g hg)))

def assess [DecidableEq K] [DecidableEq P] [DecidableEq I] (chain : Series K P I) (cut : Moment)
    (file : Record K P) (kept lost : List Moment) : Except Problem Bool :=
  (originalNoticeLists chain cut file).map (fun lists => compatibleDates lists.1 lists.2 kept lost)

theorem assess_exact [DecidableEq K] [DecidableEq P] [DecidableEq I] (chain : Series K P I) (cut : Moment)
    (file : Record K P) (kept lost : List Moment) :
    assess chain cut file kept lost = .ok true ↔ ∃ lists completion,
      originalNoticeLists chain cut file = .ok lists ∧
      (∀ d ∈ lists.1, d ∈ completion) ∧ (∀ d ∈ completion, d ∈ lists.2) ∧
      (∀ g ∈ kept, survives g (firstNotice completion) = true) ∧
      (∀ g ∈ lost, survives g (firstNotice completion) = false) := by
  cases h : originalNoticeLists chain cut file with
  | error e => simp [assess,h,Except.map]
  | ok lists =>
    simp [assess,h,Except.map,compatible_exact]

theorem omission (certain possible kept lost : List Moment) (date : Moment) :
    compatibleDates certain (possible.filter (· != date)) kept lost = true ↔
      ∃ xs, Completion certain possible kept lost xs ∧ date ∉ xs := by
  rw [compatible_exact]
  constructor
  · rintro ⟨xs,incl,sub,yes,no⟩
    refine ⟨xs,⟨incl,fun d hd => (List.mem_filter.mp (sub d hd)).1,yes,no⟩,?_⟩
    intro hd
    have neq := (List.mem_filter.mp (sub date hd)).2
    simp at neq
  · rintro ⟨xs,h,absent⟩
    refine ⟨xs,h.1,?_,h.2.2⟩
    intro d hd
    have diff : d ≠ date := fun e => absent (e ▸ hd)
    exact List.mem_filter.mpr ⟨h.2.1 d hd,by simpa using diff⟩

structure Evidence where
  maximal : List Moment
  required : List Moment
  deriving DecidableEq

def explain (certain possible kept lost : List Moment) : Option Evidence :=
  if compatibleDates certain possible kept lost then
    let maximal := availableDates possible kept
    some ⟨maximal,maximal.filter (fun d => !compatibleDates certain (possible.filter (· != d)) kept lost)⟩
  else none

theorem explain_exact (certain possible kept lost : List Moment) (out : Evidence)
    (read : explain certain possible kept lost = some out) :
    Completion certain possible kept lost out.maximal ∧
      (∀ d, d ∈ out.maximal ↔ ∃ xs, Completion certain possible kept lost xs ∧ d ∈ xs) ∧
      (∀ d, d ∈ out.required ↔ ∀ xs, Completion certain possible kept lost xs → d ∈ xs) := by
  unfold explain at read
  split at read <;> try contradiction
  rename_i ok
  cases read
  have maxOk := (maximal_exact ..).mp ok
  refine ⟨maxOk,fun d => ⟨fun hd => ⟨_,maxOk,hd⟩,fun ⟨_,h,hd⟩ => contained h d hd⟩,?_⟩
  intro d
  constructor
  · intro hd xs h
    have neg := (List.mem_filter.mp hd).2
    apply Classical.byContradiction
    intro absent
    have pos := (omission certain possible kept lost d).mpr ⟨xs,h,absent⟩
    simp [pos] at neg
  · intro all
    refine List.mem_filter.mpr ⟨all _ maxOk,?_⟩
    cases off : compatibleDates certain (possible.filter (· != d)) kept lost with
    | false => rfl
    | true =>
      obtain ⟨xs,h,absent⟩ := (omission ..).mp off
      exact False.elim (absent (all xs h))

def explainCase [DecidableEq K] [DecidableEq P] [DecidableEq I] (chain : Series K P I) (cut : Moment)
    (file : Record K P) (kept lost : List Moment) : Except Problem (Option Evidence) :=
  (originalNoticeLists chain cut file).map (fun lists => explain lists.1 lists.2 kept lost)

end Obligations.Audit.DefenceNoticeCompletion
