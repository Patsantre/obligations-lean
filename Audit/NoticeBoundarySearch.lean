import Audit.AssignedSetoffBoundary

namespace Obligations.Audit.NoticeBoundarySearch
open Surety (Moment)
open ClaimTransfer.Defences DefenceNoticeWindows AssignedSetoff

/-- От каждой совместимой комбинации временных условий оставляем одну версию
доставки. Несовместимые ветви отбрасываются сразу. -/
def representatives (cut : Moment) (fixed starts : List Moment) :
    List Moment → List Moment → List Moment → List (Option Moment)
  | tests, kept, lost =>
    match realize cut fixed starts kept lost with
    | none => []
    | some xs =>
      match tests with
      | [] => [firstNotice (fixed ++ xs)]
      | t :: ts => representatives cut fixed starts ts (t :: kept) lost ++
          representatives cut fixed starts ts kept (t :: lost)

private theorem append_mem {x : α} (as bs : List α) : x ∈ as ++ bs ↔ x ∈ as ∨ x ∈ bs := by
  induction as with
  | nil => simp
  | cons a rest ih => simp [List.mem_cons,ih,or_assoc]

theorem witness (cut : Moment) (fixed starts tests kept lost : List Moment) (b : Option Moment)
    (member : b ∈ representatives cut fixed starts tests kept lost) :
    ∃ xs, Deliveries cut starts xs ∧ Matches fixed kept lost xs ∧ firstNotice (fixed ++ xs) = b := by
  induction tests generalizing kept lost with
  | nil =>
    cases h : realize cut fixed starts kept lost with
    | none => simp [representatives,h] at member
    | some xs =>
      simp [representatives,h] at member
      obtain ⟨hit,valid⟩ := realize_sound _ _ _ _ _ _ h
      exact ⟨xs,hit,valid,member.symm⟩
  | cons t ts ih =>
    cases h : realize cut fixed starts kept lost with
    | none => simp [representatives,h] at member
    | some ys =>
      rw [representatives,h] at member
      rcases (append_mem ..).mp member with left | right
      · obtain ⟨xs,hit,⟨yes,no⟩,eq⟩ := ih _ _ left
        exact ⟨xs,hit,⟨fun g hg => yes g (.tail _ hg),no⟩,eq⟩
      · obtain ⟨xs,hit,⟨yes,no⟩,eq⟩ := ih _ _ right
        exact ⟨xs,hit,⟨yes,fun g hg => no g (.tail _ hg)⟩,eq⟩

private theorem represents (cut : Moment) (fixed starts : List Moment) :
    ∀ tests kept lost xs, Deliveries cut starts xs → Matches fixed kept lost xs →
      ∃ b ∈ representatives cut fixed starts tests kept lost,
        ∀ t ∈ tests, survives t b = survives t (firstNotice (fixed ++ xs)) := by
  intro tests
  induction tests with
  | nil =>
    intro kept lost xs delivered valid
    obtain ⟨ys,run⟩ := (realize_complete ..).mpr ⟨xs,delivered,valid⟩
    simp [representatives,run]
  | cons t ts ih =>
    intro kept lost xs delivered valid
    obtain ⟨ys,run⟩ := (realize_complete ..).mpr ⟨xs,delivered,valid⟩
    obtain ⟨yes,no⟩ := (matches_exact ..).mp valid
    cases flag : survives t (firstNotice (fixed ++ xs)) with
    | true =>
      have more := (matches_exact fixed (t :: kept) lost xs).mpr ⟨by simpa [flag] using yes,no⟩
      obtain ⟨b,hb,rest⟩ := ih (t :: kept) lost xs delivered more
      obtain ⟨zs,_,ok,eq⟩ := witness _ _ _ _ _ _ _ hb
      have atHead := ((matches_exact ..).mp ok).1 t (.head _)
      rw [eq] at atHead
      exact ⟨b,by rw [representatives,run]; exact List.mem_append_of_mem_left _ hb,
        by simpa [flag,atHead] using rest⟩
    | false =>
      have more := (matches_exact fixed kept (t :: lost) xs).mpr ⟨yes,by simpa [flag] using no⟩
      obtain ⟨b,hb,rest⟩ := ih kept (t :: lost) xs delivered more
      obtain ⟨zs,_,ok,eq⟩ := witness _ _ _ _ _ _ _ hb
      have atHead := ((matches_exact ..).mp ok).2 t (.head _)
      rw [eq] at atHead
      exact ⟨b,by rw [representatives,run]; exact List.mem_append_of_mem_right _ hb,
        by simpa [flag,atHead] using rest⟩

private def after (t : Moment) : Moment := ⟨t.day,t.withinDay+1⟩

private theorem strict_test (t : Moment) (b : Option Moment) :
    (!b.any (fun m => !t.before m)) = survives (after t) b := by
  cases b with
  | none => rfl
  | some m =>
    apply Bool.eq_iff_iff.mpr
    simp [survives,Option.any,after,Moment.before]
    omega

/-- Все моменты, по которым календарная часть зачёта различает варианты
доставки. Срок платежа у Сарбаша требует строгого предшествования. -/
def postingTests (n : Setoff.Notice P) (d : Discharge.Duty String P) (basis : Moment) :=
  basis :: d.case.schedule.opens :: after basis ::
    ((n.activeCalendar d).toOption.getD []).map (fun p => after p.when)

private theorem sums_agree (ps : List Delay.Entry) (f g : Delay.Entry → Bool)
    (agree : ∀ p ∈ ps, f p = g p) (acc : Nat) :
    ps.foldl (fun x p => if f p then x+p.amount else x) acc =
    ps.foldl (fun x p => if g p then x+p.amount else x) acc := by
  induction ps generalizing acc with
  | nil => rfl
  | cons p ps ih =>
    simp only [List.foldl_cons,agree p (.head _)]
    exact ih (fun q hq => agree q (.tail _ hq)) _

private theorem eligible_agrees (r : Reading) (n : Setoff.Notice P) (d : Discharge.Duty String P)
    (basis cut : Moment) (a b : Option Moment)
    (agree : ∀ t ∈ postingTests n d basis, survives t a = survives t b) :
    eligible r n d basis cut a = eligible r n d basis cut b := by
  have hb := agree basis (.head _)
  have ho := agree d.case.schedule.opens (.tail _ (.head _))
  have hs : a.any (fun t => !basis.before t) = b.any (fun t => !basis.before t) := by
    have test := agree (after basis) (.tail _ (.tail _ (.head _)))
    rw [← strict_test,← strict_test] at test
    simpa using congrArg Bool.not test
  cases h : n.activeCalendar d with
  | error =>
    cases term : n.active.term <;> simp [eligible,term,h,hb,ho,hs,Except.mapError,bind,Except.bind]
  | ok ps =>
    have eq (p : Delay.Entry) (hp : p ∈ ps) :
        (!cut.before p.when && (r == .plenum54 || !a.any (fun t => !p.when.before t))) =
        (!cut.before p.when && (r == .plenum54 || !b.any (fun t => !p.when.before t))) := by
      have test := agree (after p.when) (.tail _ (.tail _ (.tail _ (by
        simpa only [h,Except.toOption,Option.getD] using List.mem_map_of_mem (fun q : Delay.Entry => after q.when) hp))))
      simp only [strict_test,test]
    have sums := sums_agree ps _ _ eq 0
    cases term : n.active.term <;> simp only [eligible,term,h,hb,ho,hs,Except.mapError,bind,Except.bind,pure,Except.pure,sums]

/-- Для фиксированного заявления список содержит только реально достижимые
результаты книги, совместимые со всеми указанными возражениями. -/
def postings [DecidableEq P] (book : Discharge.Book String P) (holder : P) (unchanged : Setoff.Result P)
    (asked assigned : Subsidiary.Portion) (r : Reading) (n : Setoff.Notice P) (d : Discharge.Duty String P)
    (basis cut : Moment) (fixed starts kept lost : List Moment) :=
  (representatives cut fixed starts (postingTests n d basis) kept lost).map
    (postAtBoundary book holder unchanged asked assigned r n d basis cut)

private theorem map_exact (cut : Moment) (fixed starts tests kept lost : List Moment)
    (value : Option Moment → α) (result : α)
    (respects : ∀ a b, (∀ t ∈ tests, survives t a = survives t b) → value a = value b) :
    result ∈ (representatives cut fixed starts tests kept lost).map value ↔
      ∃ xs, Deliveries cut starts xs ∧ Matches fixed kept lost xs ∧ value (firstNotice (fixed ++ xs)) = result := by
  constructor
  · intro member
    obtain ⟨b,hb,rfl⟩ := List.mem_map.mp member
    obtain ⟨xs,hit,ok,eq⟩ := witness _ _ _ _ _ _ _ hb
    exact ⟨xs,hit,ok,by rw [eq]⟩
  · rintro ⟨xs,hit,ok,rfl⟩
    obtain ⟨b,hb,agree⟩ := represents cut fixed starts tests kept lost xs hit ok
    exact List.mem_map.mpr ⟨b,hb,respects _ _ agree⟩

theorem postings_exact [DecidableEq P] (book : Discharge.Book String P) (holder : P) (unchanged : Setoff.Result P)
    (asked assigned : Subsidiary.Portion) (r : Reading) (n : Setoff.Notice P) (d : Discharge.Duty String P)
    (basis cut : Moment) (fixed starts kept lost : List Moment) (result : Except Issue (Setoff.Result P)) :
    result ∈ postings book holder unchanged asked assigned r n d basis cut fixed starts kept lost ↔
      ∃ xs, Deliveries cut starts xs ∧ Matches fixed kept lost xs ∧
        postAtBoundary book holder unchanged asked assigned r n d basis cut (firstNotice (fixed ++ xs)) = result := by
  apply map_exact
  intro a b agree
  simp only [postAtBoundary,eligible_agrees r n d basis cut a b agree]

/-- Первый столбец — основное чтение, второй — позднейшее. Оба расчёта
используют одну версию фактов, включая момент уведомления. -/
def compareReadings [DecidableEq P] (book : Discharge.Book String P) (holder : P) (unchanged : Setoff.Result P)
    (asked assigned : Subsidiary.Portion) (n : Setoff.Notice P) (d : Discharge.Duty String P)
    (basis cut : Moment) (fixed starts kept lost : List Moment) :=
  let post := fun r => postAtBoundary book holder unchanged asked assigned r n d basis cut
  (representatives cut fixed starts (postingTests n d basis) kept lost).map
    (fun b => (post .sarbash2016 b, post .plenum54 b))

theorem compareReadings_exact [DecidableEq P] (book : Discharge.Book String P) (holder : P)
    (unchanged : Setoff.Result P) (asked assigned : Subsidiary.Portion) (n : Setoff.Notice P)
    (d : Discharge.Duty String P) (basis cut : Moment) (fixed starts kept lost : List Moment) (pair) :
    pair ∈ compareReadings book holder unchanged asked assigned n d basis cut fixed starts kept lost ↔
      ∃ xs, Deliveries cut starts xs ∧ Matches fixed kept lost xs ∧
        let post := fun r => postAtBoundary book holder unchanged asked assigned r n d basis cut
          (firstNotice (fixed ++ xs))
        (post .sarbash2016, post .plenum54) = pair := by
  apply map_exact
  intro a b agree
  simp only [postAtBoundary,eligible_agrees .sarbash2016 n d basis cut a b agree,
    eligible_agrees .plenum54 n d basis cut a b agree]

end Obligations.Audit.NoticeBoundarySearch
