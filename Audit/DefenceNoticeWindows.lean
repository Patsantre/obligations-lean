import Obligations.TransferredDefences

namespace Obligations.Audit.DefenceNoticeWindows
open Surety (Moment)
open ClaimTransfer Defences

private def le (a b : Moment) := b.before a = false
private theorem trans (a b c : Moment) (h : le a b) (j : le b c) : le a c := by
  simp [le,Moment.before] at *
  omega

/-- Каждое спорное письмо может остаться недоставленным или получить
одну дату в собственном интервале от нижней границы до среза. -/
inductive Deliveries (cut : Moment) : List Moment → List Moment → Prop where
  | nil : Deliveries cut [] []
  | omit {lo rest xs} : Deliveries cut rest xs → Deliveries cut (lo :: rest) xs
  | received {lo t rest xs} : t.before lo = false → cut.before t = false →
      Deliveries cut rest xs → Deliveries cut (lo :: rest) (t :: xs)

private def floorDate (lo : Moment) : List Moment → Moment
  | [] => lo
  | g :: gs => floorDate (if lo.before g then g else lo) gs

private theorem floor_le (lo t : Moment) (gs : List Moment) :
    le (floorDate lo gs) t ↔ le lo t ∧ ∀ g ∈ gs, le g t := by
  induction gs generalizing lo with
  | nil => simp [floorDate]
  | cons g gs ih =>
    rw [floorDate,ih]
    simp only [List.mem_cons,forall_eq_or_imp]
    cases comp : lo.before g <;> simp [le,Moment.before] at comp ⊢ <;> omega

private def candidates (cut : Moment) (gs : List Moment) : List Moment → List Moment
  | [] => []
  | lo :: rest =>
    let t := floorDate lo gs
    if cut.before t then candidates cut gs rest else t :: candidates cut gs rest

private theorem chosen (cut : Moment) (gs starts : List Moment) :
    Deliveries cut starts (candidates cut gs starts) ∧
    ∀ t ∈ candidates cut gs starts, ∀ g ∈ gs, le g t := by
  induction starts with
  | nil => exact ⟨.nil,by simp [candidates]⟩
  | cons lo rest ih =>
    let t := floorDate lo gs
    have self : le t t := by simp [le,Moment.before]
    obtain ⟨lower,grounds⟩ := (floor_le lo t gs).mp self
    cases clock : cut.before (floorDate lo gs) <;> simp [candidates,clock]
    · exact ⟨.received lower clock ih.1,grounds,ih.2⟩
    · exact ⟨.omit ih.1,ih.2⟩

private theorem earliest {cut : Moment} {starts xs : List Moment} (gs : List Moment)
    (h : Deliveries cut starts xs) (eligible : ∀ t ∈ xs, ∀ g ∈ gs, le g t) :
    ∀ t ∈ xs, ∃ d ∈ candidates cut gs starts, le d t := by
  induction h with
  | nil => simp
  | @omit lo rest xs _ ih =>
    intro t ht
    obtain ⟨d,hd,dt⟩ := ih eligible t ht
    exact ⟨d,by cases clock : cut.before (floorDate lo gs) <;> simp [candidates,clock,hd],dt⟩
  | @received lo t rest xs lower clock _ ih =>
    have dt := (floor_le lo t gs).mpr ⟨lower,eligible t (.head _)⟩
    have visible := trans _ _ cut dt clock
    unfold le at visible
    simp only [candidates,visible,if_false,Bool.false_eq_true]
    rintro u (hu : u ∈ t :: xs)
    rcases List.mem_cons.mp hu with rfl | tail
    · exact ⟨_,.head _,dt⟩
    · obtain ⟨d,hd,du⟩ := ih (fun z hz => eligible z (.tail _ hz)) u tail
      exact ⟨d,.tail _ hd,du⟩

def realize (cut : Moment) (fixed starts kept lost : List Moment) : Option (List Moment) :=
  let xs := candidates cut kept starts
  if fixed.all (fun d => kept.all (fun g => !d.before g)) &&
      lost.all (fun g => (fixed ++ xs).any (fun d => d.before g)) then some xs else none

def Matches (fixed kept lost xs : List Moment) :=
  (∀ g ∈ kept, ∀ d ∈ fixed ++ xs, d.before g = false) ∧
  (∀ g ∈ lost, ∃ d ∈ fixed ++ xs, d.before g = true)

private theorem in_parts {d : Moment} (as bs : List Moment) (h : d ∈ as ++ bs) : d ∈ as ∨ d ∈ bs := by
  induction as with
  | nil => exact Or.inr h
  | cons a rest ih =>
    rcases List.mem_cons.mp h with rfl | tail
    · exact Or.inl (.head _)
    · exact (ih tail).imp (List.Mem.tail _) id

theorem realize_sound (cut : Moment) (fixed starts kept lost xs : List Moment)
    (run : realize cut fixed starts kept lost = some xs) :
    Deliveries cut starts xs ∧ Matches fixed kept lost xs := by
  dsimp only [realize] at run
  split at run <;> try contradiction
  rename_i checked
  cases run
  obtain ⟨delivered,valid⟩ := chosen cut kept starts
  simp only [Bool.and_eq_true,List.all_eq_true,List.any_eq_true] at checked
  refine ⟨delivered,?_,checked.2⟩
  intro g hg d hd
  rcases in_parts _ _ hd with base | window
  · simpa using checked.1 d base g hg
  · exact valid d window g hg

theorem realize_complete (cut : Moment) (fixed starts kept lost : List Moment) :
    (∃ xs, realize cut fixed starts kept lost = some xs) ↔
      ∃ xs, Deliveries cut starts xs ∧ Matches fixed kept lost xs := by
  constructor
  · rintro ⟨xs,run⟩
    exact ⟨xs,realize_sound _ _ _ _ _ _ run⟩
  · rintro ⟨xs,h,yes,no⟩
    refine ⟨candidates cut kept starts,?_⟩
    dsimp only [realize]
    apply if_pos
    simp only [Bool.and_eq_true,List.all_eq_true,List.any_eq_true]
    refine ⟨fun d hd g hg => by simpa using yes g hg d (List.mem_append_of_mem_left _ hd),?_⟩
    intro g hg
    obtain ⟨t,member,early⟩ := no g hg
    rcases in_parts _ _ member with base | window
    · exact ⟨t,List.mem_append_of_mem_left _ base,early⟩
    · obtain ⟨d,hd,before⟩ := earliest kept h
        (fun v hv k hk => yes k hk v (List.mem_append_of_mem_right _ hv)) t window
      refine ⟨d,List.mem_append_of_mem_right _ hd,?_⟩
      simp [le,Moment.before] at before early ⊢
      omega

def assess [DecidableEq K] [DecidableEq P] [DecidableEq I] (chain : Series K P I) (cut : Moment)
    (file : Record K P) (kept lost : List Moment) : Except Problem (Option (List Moment)) :=
  (originalNoticeWindows chain cut file).map (fun docs => realize cut docs.1 docs.2 kept lost)

theorem matches_exact (fixed kept lost xs : List Moment) :
    Matches fixed kept lost xs ↔
      (∀ g ∈ kept, survives g (firstNotice (fixed ++ xs)) = true) ∧
      (∀ g ∈ lost, survives g (firstNotice (fixed ++ xs)) = false) := by
  have neg (g : Moment) :
      (∃ d ∈ fixed ++ xs, d.before g = true) ↔ survives g (firstNotice (fixed ++ xs)) = false := by
    cases flag : survives g (firstNotice (fixed ++ xs)) with
    | true =>
      simp only [Bool.true_eq_false,iff_false]
      rintro ⟨d,hd,early⟩
      have late := (survivesFirstNotice ..).mp flag d hd
      simp [early] at late
    | false =>
      simp only [iff_true]
      apply Classical.byContradiction
      intro none
      have yes := (survivesFirstNotice g (fixed ++ xs)).mpr (fun d hd => by
        cases h : d.before g <;> first | rfl | exact False.elim (none ⟨d,hd,h⟩))
      simp [flag] at yes
  exact ⟨fun ⟨yes,no⟩ => ⟨fun g hg => (survivesFirstNotice ..).mpr (yes g hg),fun g hg => (neg g).mp (no g hg)⟩,
    fun ⟨yes,no⟩ => ⟨fun g hg => (survivesFirstNotice ..).mp (yes g hg),fun g hg => (neg g).mpr (no g hg)⟩⟩

theorem assess_exact [DecidableEq K] [DecidableEq P] [DecidableEq I] (chain : Series K P I) (cut : Moment)
    (file : Record K P) (kept lost : List Moment) :
    (∃ chosenDates, assess chain cut file kept lost = .ok (some chosenDates)) ↔
      ∃ docs xs, originalNoticeWindows chain cut file = .ok docs ∧ Deliveries cut docs.2 xs ∧
        (∀ g ∈ kept, survives g (firstNotice (docs.1 ++ xs)) = true) ∧
        (∀ g ∈ lost, survives g (firstNotice (docs.1 ++ xs)) = false) := by
  cases h : originalNoticeWindows chain cut file with
  | error => simp [assess,h,Except.map]
  | ok docs => simp [assess,h,Except.map,realize_complete,matches_exact]

/-- Вопрос об ещё одном основании при уже заданных исходах остальных.
При несовместимых исходных условиях возвращается пустой список. -/
def possibleOutcomes [DecidableEq K] [DecidableEq P] [DecidableEq I]
    (chain : Series K P I) (cut : Moment) (file : Record K P)
    (kept lost : List Moment) (ground : Moment) : Except Problem (List Bool) :=
  (originalNoticeWindows chain cut file).map fun docs =>
    [true, false].filter fun keep =>
      (realize cut docs.1 docs.2 (if keep then ground :: kept else kept)
        (if keep then lost else ground :: lost)).isSome

theorem possibleOutcomes_exact [DecidableEq K] [DecidableEq P] [DecidableEq I]
    (chain : Series K P I) (cut : Moment) (file : Record K P)
    (kept lost : List Moment) (ground : Moment) (outcome : Bool) :
    (∃ outcomes, possibleOutcomes chain cut file kept lost ground = .ok outcomes ∧ outcome ∈ outcomes) ↔
      ∃ docs xs, originalNoticeWindows chain cut file = .ok docs ∧ Deliveries cut docs.2 xs ∧
        Matches docs.1 kept lost xs ∧ survives ground (firstNotice (docs.1 ++ xs)) = outcome := by
  cases h : originalNoticeWindows chain cut file with
  | error => simp [possibleOutcomes,h,Except.map]
  | ok docs =>
    simp only [possibleOutcomes,h,Except.map,Except.ok.injEq,exists_eq_left',exists_eq_left,
      List.mem_filter]
    have some_iff {α : Type} (x : Option α) : x.isSome = true ↔ ∃ v, x = some v := by
      cases x <;> simp
    cases outcome <;>
      simp [some_iff,realize_complete,matches_exact,and_assoc,and_comm,and_left_comm]

private theorem omitAll (cut : Moment) (starts : List Moment) : Deliveries cut starts [] := by
  induction starts with
  | nil => exact .nil
  | cons _ _ ih => exact .omit ih

private theorem deliverOne (cut t : Moment) (starts : List Moment)
    (visible : cut.before t = false) (member : t ∈ starts) : Deliveries cut starts [t] := by
  induction starts with
  | nil => contradiction
  | cons x rest ih =>
    rcases List.mem_cons.mp member with rfl | tail
    · exact .received (by simp [Moment.before]) visible (omitAll ..)
    · exact .omit (ih tail)

theorem lowerBound {cut : Moment} {starts xs : List Moment} (h : Deliveries cut starts xs) :
    ∀ t ∈ xs, ∃ d ∈ starts, le d t := by
  induction h with
  | nil => simp
  | omit _ ih =>
    intro t ht
    obtain ⟨d,hd,dt⟩ := ih t ht
    exact ⟨d,.tail _ hd,dt⟩
  | received lower _ _ ih =>
    intro t ht
    rcases List.mem_cons.mp ht with rfl | tail
    · exact ⟨_,.head _,lower⟩
    · obtain ⟨d,hd,dt⟩ := ih t tail
      exact ⟨d,.tail _ hd,dt⟩

/-- Экстремальные ответы для одного основания на дату оценки:
сохранение возможно при отсутствии всех спорных доставок, утрата —
при достаточно ранней доставке хотя бы одного письма. -/
theorem single_extremes (cut g : Moment) (fixed starts : List Moment)
    (arose : cut.before g = false) :
    ((∃ xs, Deliveries cut starts xs ∧ Matches fixed [g] [] xs) ↔
      survives g (firstNotice fixed) = true) ∧
    ((∃ xs, Deliveries cut starts xs ∧ Matches fixed [] [g] xs) ↔
      survives g (firstNotice (fixed ++ starts)) = false) := by
  constructor
  · rw [survivesFirstNotice]
    constructor
    · rintro ⟨xs,_,yes,_⟩ t ht
      exact yes g (.head _) t (List.mem_append_of_mem_left _ ht)
    · intro yes
      exact ⟨[],omitAll ..,by simpa [Matches] using yes⟩
  · have eq := matches_exact fixed [] [g] starts
    simp [Matches] at eq
    rw [← eq]
    constructor
    · rintro ⟨xs,h,_,no⟩
      obtain ⟨t,ht,early⟩ := no g (.head _)
      rcases in_parts _ _ ht with base | optional
      · exact ⟨t,List.mem_append_of_mem_left _ base,early⟩
      · obtain ⟨d,hd,dt⟩ := lowerBound h t optional
        refine ⟨d,List.mem_append_of_mem_right _ hd,?_⟩
        simp [le,Moment.before] at dt early ⊢
        omega
    · rintro ⟨d,hd,early⟩
      rcases in_parts _ _ hd with base | optional
      · exact ⟨[],omitAll ..,by simpa [Matches] using (show ∃ t ∈ fixed, t.before g = true from ⟨d,base,early⟩)⟩
      · have visible : cut.before d = false := by
          simp [Moment.before] at arose early ⊢
          omega
        exact ⟨[d],deliverOne _ _ _ visible optional,by
          constructor
          · simp
          · intro u hu
            have same : u = g := by simpa using hu
            subst u
            exact ⟨d,List.mem_append_of_mem_right _ (.head _),early⟩⟩

/-- Три ответа основной модели следуют из множества возможных исходов
на одной выписке. Сравнение относится к уже возникшему основанию. -/
theorem admits_by_windows [DecidableEq K] [DecidableEq P] [DecidableEq I]
    (chain : Series K P I) (cut g : Moment) (file : Record K P)
    (docs : List Moment × List Moment) (read : originalNoticeWindows chain cut file = .ok docs)
    (arose : cut.before g = false) :
    ∃ dates, originalNoticeDates chain cut file = .ok dates ∧
      dates.admits g =
        (if (realize cut docs.1 docs.2 [g] []).isSome then
           if (realize cut docs.1 docs.2 [] [g]).isSome then .error .delivery else .ok true
         else .ok false) := by
  obtain ⟨dates,ok,agree⟩ := windows_dates chain cut file docs read
  obtain ⟨fixed,allDates⟩ := agree g
  obtain ⟨keep,lose⟩ := single_extremes cut g docs.1 docs.2 arose
  have some_iff {α : Type} (x : Option α) : x.isSome = true ↔ ∃ v, x = some v := by
    cases x <;> simp
  have yes := (some_iff _).trans ((realize_complete cut docs.1 docs.2 [g] []).trans keep)
  have no := (some_iff _).trans ((realize_complete cut docs.1 docs.2 [] [g]).trans lose)
  refine ⟨dates,ok,?_⟩
  simp only [NoticeDates.admits,fixed,allDates,yes,no]
  cases survives g (firstNotice docs.1) <;> cases survives g (firstNotice (docs.1 ++ docs.2)) <;> rfl

end Obligations.Audit.DefenceNoticeWindows
