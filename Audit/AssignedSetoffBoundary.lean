import Obligations.AssignedSetoff
import Audit.FirstNoticeRealization

namespace Obligations.Audit.AssignedSetoffBoundary
open Surety (Moment)
open AssignedSetoff

/-- Отсутствие доставки к срезу даёт самую позднюю границу. -/
def Ordered : Option Moment → Option Moment → Prop
  | _, none => True
  | none, some _ => False
  | some a, some b => b.before a = false

private theorem survives_later (t : Moment) {a b} (order : Ordered a b) :
    ClaimTransfer.Defences.survives t a = true → ClaimTransfer.Defences.survives t b = true := by
  cases a <;> cases b <;> simp [Ordered,ClaimTransfer.Defences.survives,Option.any,Moment.before] at * <;> omega

private theorem strict_later (t : Moment) {a b} (order : Ordered a b) :
    (!a.any (fun m => !t.before m)) = true → (!b.any (fun m => !t.before m)) = true := by
  cases a <;> cases b <;> simp [Ordered,Option.any,Moment.before] at * <;> omega

private theorem sum_mono (parts : List Delay.Entry) (left right : Delay.Entry → Bool)
    (allowed : ∀ p, left p = true → right p = true) (x y : Nat) (initial : x ≤ y) :
    parts.foldl (fun n p => if left p then n+p.amount else n) x ≤
    parts.foldl (fun n p => if right p then n+p.amount else n) y := by
  induction parts generalizing x y with
  | nil => exact initial
  | cons p _ ih =>
    apply ih
    cases l : left p <;> cases r : right p <;> simp [l,r] <;>
      first | omega | exact False.elim (by simpa [r] using allowed p l)

private def barred (reading : Reading) (basis opens cut : Moment) (b : Option Moment) :=
  cut.before basis || !ClaimTransfer.Defences.survives basis b ||
      (reading == .sarbash2016 && b.any (fun t => !basis.before t)) ||
    (reading != .plenum54 && !ClaimTransfer.Defences.survives opens b)

private theorem still_open (reading : Reading) (basis opens cut : Moment) {a b} (order : Ordered a b)
    (openAt : barred reading basis opens cut a = false) : barred reading basis opens cut b = false := by
  simp [barred] at openAt ⊢
  refine ⟨⟨⟨openAt.1.1.1,survives_later _ order openAt.1.1.2⟩,?_⟩,fun h => survives_later _ order (openAt.2 h)⟩
  intro h
  simpa using strict_later basis order (by simpa using openAt.1.2 h)

theorem eligible_mono (reading : Reading) (n : Setoff.Notice P) (d : Discharge.Duty String P)
    (basis cut : Moment) {early late : Option Moment} (order : Ordered early late)
    {x y : Nat} (first : eligible reading n d basis cut early = .ok x)
    (last : eligible reading n d basis cut late = .ok y) : x ≤ y := by
  cases e : barred reading basis d.case.schedule.opens cut early with
  | true =>
    unfold barred at e
    simp [eligible,e,pure,Except.pure] at first
    omega
  | false =>
    have later := still_open _ _ _ _ order e
    unfold barred at e later
    cases term : n.active.term <;>
      simp only [eligible,e,later,term,Bool.false_eq_true,if_false,pure,Except.pure,bind,Except.bind] at first last <;>
      first | cases first; cases last; exact Nat.le_refl _ | skip
    all_goals
      cases cal : n.activeCalendar d <;> simp only [cal,Except.mapError,Except.bind,Except.ok.injEq] at first last
      subst x
      subst y
      apply sum_mono _ _ _ _ _ _ (Nat.le_refl 0)
      intro p ok
      simp only [Bool.and_eq_true,Bool.or_eq_true] at ok ⊢
      exact ⟨ok.1,ok.2.imp_right (strict_later p.when order)⟩

/-- При фиксированных фактах и успешном расчёте по обеим трактовкам
предел встречной суммы по основному чтению не выше предела по Пленуму № 54. -/
theorem reading_amounts (n : Setoff.Notice P) (d : Discharge.Duty String P)
    (basis cut : Moment) (b : Option Moment) {primary later : Nat}
    (book : eligible .sarbash2016 n d basis cut b = .ok primary)
    (plenum : eligible .plenum54 n d basis cut b = .ok later) : primary ≤ later := by
  cases e : barred .sarbash2016 basis d.case.schedule.opens cut b with
  | true =>
    unfold barred at e
    simp only [eligible,e,if_true,pure,Except.pure,Except.ok.injEq] at book
    omega
  | false =>
    have allowed : barred .plenum54 basis d.case.schedule.opens cut b = false := by
      simp [barred] at e ⊢
      exact e.1.1
    unfold barred at e allowed
    cases term : n.active.term <;>
      simp only [eligible,e,allowed,term,Bool.false_eq_true,if_false,pure,Except.pure,bind,Except.bind] at book plenum <;>
      first | cases book; cases plenum; exact Nat.le_refl _ | skip
    all_goals
      cases cal : n.activeCalendar d <;> simp only [cal,Except.mapError,Except.bind,Except.ok.injEq] at book plenum
      subst primary
      subst later
      apply sum_mono _ _ _ _ _ _ (Nat.le_refl 0)
      intro p ok
      simp only [Bool.and_eq_true] at ok
      simpa using ok.1

private theorem earlier_defined (reading : Reading) (n : Setoff.Notice P) (d : Discharge.Duty String P)
    (basis cut : Moment) {early late : Option Moment} (order : Ordered early late) {hi : Nat}
    (last : eligible reading n d basis cut late = .ok hi) :
    ∃ amount, eligible reading n d basis cut early = .ok amount := by
  cases e : barred reading basis d.case.schedule.opens cut early with
  | true =>
    unfold barred at e
    simp [eligible,e,pure,Except.pure]
  | false =>
    have later := still_open _ _ _ _ order e
    unfold barred at e later
    cases term : n.active.term <;> cases cal : n.activeCalendar d <;>
      simp [eligible,e,later,term,cal,Except.mapError,bind,Except.bind,pure,Except.pure] at last ⊢

open ClaimTransfer.Defences

private theorem ordered_of_survives {a b : Option Moment}
    (extendsTo : ∀ t, survives t a = true → survives t b = true) : Ordered a b := by
  cases b with
  | none => cases a <;> trivial
  | some last =>
    cases a with
    | none =>
      have h := extendsTo ⟨last.day+1,0⟩ rfl
      simp [survives,Option.any,Moment.before] at h
    | some first =>
      simpa [Ordered,survives,Option.any] using extendsTo first (aroseAtBoundary _)

theorem delivery_bounds {cut : Moment} (fixed starts xs : List Moment)
    (delivery : DefenceNoticeWindows.Deliveries cut starts xs) :
    Ordered (firstNotice (fixed ++ starts)) (firstNotice (fixed ++ xs)) ∧
      Ordered (firstNotice (fixed ++ xs)) (firstNotice fixed) := by
  have parts (t : Moment) (a b : List Moment) : t ∈ a ++ b ↔ t ∈ a ∨ t ∈ b := by
    induction a with
    | nil => simp
    | cons x a ih => simp [List.mem_cons,ih,or_assoc]
  constructor <;> apply ordered_of_survives <;> intro t good <;> rw [survivesFirstNotice] at good ⊢
  · intro d hd
    rcases (parts ..).mp hd with known | uncertain
    · exact good d (List.mem_append_of_mem_left _ known)
    · obtain ⟨lo,member,lower⟩ := DefenceNoticeWindows.lowerBound delivery d uncertain
      change d.before lo = false at lower
      have h := good lo (List.mem_append_of_mem_right _ member)
      simp [Moment.before] at lower h ⊢
      omega
  · exact fun d hd => good d (List.mem_append_of_mem_left _ hd)

/-- Одна версия доставки определяет и момент для возражений, и предел
доступной встречной суммы. Равные крайние суммы определяют все промежуточные
при успешной проверке календаря. -/
theorem eligible_bounds (reading : Reading) (n : Setoff.Notice P) (d : Discharge.Duty String P)
    (basis cut : Moment) (fixed starts xs : List Moment)
    (delivery : DefenceNoticeWindows.Deliveries cut starts xs) {lo amount hi : Nat}
    (first : eligible reading n d basis cut (firstNotice (fixed ++ starts)) = .ok lo)
    (actual : eligible reading n d basis cut (firstNotice (fixed ++ xs)) = .ok amount)
    (last : eligible reading n d basis cut (firstNotice fixed) = .ok hi) :
    lo ≤ amount ∧ amount ≤ hi := by
  obtain ⟨left,right⟩ := delivery_bounds fixed starts xs delivery
  exact ⟨eligible_mono _ _ _ _ _ left first actual,eligible_mono _ _ _ _ _ right actual last⟩

theorem equal_extremes (reading : Reading) (n : Setoff.Notice P) (d : Discharge.Duty String P)
    (basis cut : Moment) (fixed starts xs : List Moment)
    (delivery : DefenceNoticeWindows.Deliveries cut starts xs) {amount : Nat}
    (first : eligible reading n d basis cut (firstNotice (fixed ++ starts)) = .ok amount)
    (last : eligible reading n d basis cut (firstNotice fixed) = .ok amount) :
    eligible reading n d basis cut (firstNotice (fixed ++ xs)) = .ok amount := by
  obtain ⟨_,right⟩ := delivery_bounds fixed starts xs delivery
  obtain ⟨v,hv⟩ := earlier_defined reading n d basis cut right last
  obtain ⟨lo,hi⟩ := eligible_bounds reading n d basis cut fixed starts xs delivery first hv last
  exact (Nat.le_antisymm hi lo) ▸ hv

private theorem same_boundary {a b : Option Moment} (agree : ∀ t, survives t a = survives t b) : a = b := by
  have ab := ordered_of_survives (a := a) (b := b) (fun t yes => (agree t) ▸ yes)
  have ba := ordered_of_survives (a := b) (b := a) (fun t yes => (agree t).symm ▸ yes)
  cases a with
  | none => cases b <;> simp_all [Ordered]
  | some a =>
    cases b with
    | none => contradiction
    | some b =>
      cases a; cases b
      simp [Ordered,Moment.before] at ab ba
      congr 2 <;> omega

/-- Границы, по которым механизм зачёта действительно читает дело, дают
тот же предел суммы при каждой допустимой интервальной версии доставки. -/
theorem case_equal_extremes [DecidableEq P] (c : Case P) (file : Record String P)
    (reading : Reading) (n : Setoff.Notice P) (d : Discharge.Duty String P)
    (basis cut : Moment) (docs : List Moment × List Moment) (dates : NoticeDates)
    (windows : originalNoticeWindows c.chain cut file = .ok docs)
    (read : originalNoticeDates c.chain cut file = .ok dates) {amount : Nat}
    (first : eligible reading n d basis cut dates.earliestPossible = .ok amount)
    (last : eligible reading n d basis cut dates.certain = .ok amount) :
    ∀ xs, DefenceNoticeWindows.Deliveries cut docs.2 xs →
      eligible reading n d basis cut (firstNotice (docs.1 ++ xs)) = .ok amount := by
  obtain ⟨observed,ok,agree⟩ := windows_dates c.chain cut file docs windows
  rw [read] at ok
  cases ok
  rw [same_boundary (fun t => (agree t).1)] at last
  rw [same_boundary (fun t => (agree t).2)] at first
  exact fun xs delivery => equal_extremes reading n d basis cut _ _ xs delivery first last

private theorem same_activePortion (asked : Subsidiary.Portion) {lo x hi : Nat}
    (lower : lo ≤ x) (upper : x ≤ hi) (equal : activePortion asked lo = activePortion asked hi) :
    activePortion asked x = activePortion asked hi := by
  have ends := congrArg Subsidiary.Portion.hi equal
  change max (max asked.lo 0) (min asked.hi lo) = max (max asked.lo 0) (min asked.hi hi) at ends
  change Subsidiary.Portion.mk _ (max (max asked.lo 0) (min asked.hi x)) =
    Subsidiary.Portion.mk _ (max (max asked.lo 0) (min asked.hi hi))
  congr 1 <;> omega

/-- Если обе крайние суммы охватывают одинаковую заявленную часть требования,
все версии доставки дают одну книгу проводок (либо одну ошибку книги).
Пустая уступленная часть также устраняет зависимость от промежуточной суммы. -/
theorem case_posting [DecidableEq P] (c : Case P) (file : Record String P)
    (book : Discharge.Book String P) (holder : P) (unchanged : Setoff.Result P)
    (asked assigned : Subsidiary.Portion) (reading : Reading) (n : Setoff.Notice P)
    (d : Discharge.Duty String P) (basis cut : Moment)
    (docs : List Moment × List Moment) (dates : NoticeDates)
    (windows : originalNoticeWindows c.chain cut file = .ok docs)
    (read : originalNoticeDates c.chain cut file = .ok dates) {lo hi : Nat}
    (first : eligible reading n d basis cut dates.earliestPossible = .ok lo)
    (last : eligible reading n d basis cut dates.certain = .ok hi)
    (stable : activePortion asked lo = activePortion asked hi ∨ assigned.hi = assigned.lo)
    (xs : List Moment) (delivery : DefenceNoticeWindows.Deliveries cut docs.2 xs) :
    let post := postAtBoundary book holder unchanged asked assigned reading n d basis cut
    post (firstNotice (docs.1 ++ xs)) = post dates.certain := by
  obtain ⟨observed,ok,agree⟩ := windows_dates c.chain cut file docs windows
  rw [read] at ok
  cases ok
  have certain := same_boundary (fun t => (agree t).1)
  have earliest := same_boundary (fun t => (agree t).2)
  rw [earliest] at first
  rw [certain] at last ⊢
  obtain ⟨_,right⟩ := delivery_bounds docs.1 docs.2 xs delivery
  obtain ⟨v,hv⟩ := earlier_defined reading n d basis cut right last
  obtain ⟨lower,upper⟩ := eligible_bounds reading n d basis cut _ _ _ delivery first hv last
  rcases stable with active | empty
  · simp [postAtBoundary,hv,last,same_activePortion asked lower upper active,bind,Except.bind]
  · simp [postAtBoundary,hv,last,empty,bind,Except.bind]

/-- Критерий совместимости результата книги зачёта и всех заданных
исходов возражений на одной выписке. Переменная b задаёт первую доставку
либо отсутствие доставки. Остальные даты можно восстановить по критерию. -/
theorem joint_boundary_exact [DecidableEq P] (c : Case P) (file : Record String P)
    (book : Discharge.Book String P) (holder : P) (unchanged : Setoff.Result P)
    (asked assigned : Subsidiary.Portion) (reading : Reading) (n : Setoff.Notice P)
    (d : Discharge.Duty String P) (basis cut : Moment)
    (docs : List Moment × List Moment) (read : originalNoticeWindows c.chain cut file = .ok docs)
    (kept lost : List Moment) (result : Except Issue (Setoff.Result P)) :
    let post := postAtBoundary book holder unchanged asked assigned reading n d basis cut
    (∃ b, FirstNoticeRealization.possible cut docs.1 docs.2 b = true ∧
      (∀ g ∈ kept, survives g b = true) ∧ (∀ g ∈ lost, survives g b = false) ∧ post b = result) ↔
    ∃ evidence xs, originalNoticeWindows c.chain cut file = .ok evidence ∧
      DefenceNoticeWindows.Deliveries cut evidence.2 xs ∧ DefenceNoticeWindows.Matches evidence.1 kept lost xs ∧
      post (firstNotice (evidence.1 ++ xs)) = result := by
  dsimp only
  constructor
  · rintro ⟨b,possible,yes,no,posted⟩
    obtain ⟨xs,delivered,rfl⟩ := (FirstNoticeRealization.possible_exact ..).mp possible
    exact ⟨docs,xs,read,delivered,(DefenceNoticeWindows.matches_exact ..).mpr ⟨yes,no⟩,posted⟩
  · rintro ⟨evidence,xs,same,delivered,valid,posted⟩
    rw [read] at same
    cases same
    obtain ⟨yes,no⟩ := (DefenceNoticeWindows.matches_exact ..).mp valid
    exact ⟨_,(FirstNoticeRealization.possible_exact ..).mpr ⟨xs,delivered,rfl⟩,yes,no,posted⟩

end Obligations.Audit.AssignedSetoffBoundary
