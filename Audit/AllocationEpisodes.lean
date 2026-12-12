import Audit.RedressRoster
import Audit.AllocationSearch
import Audit.CourtAwardHistory

/- Общий итог присуждённых неустоек по самостоятельным эпизодам.
Одна сумма по эпизоду должна объяснять все срезы убытков и платежей.
Пробел, ошибка источника и отсутствие денежного решения различаются. -/
namespace Obligations.Audit.AllocationEpisodes
open Consistency Composition AllocationSearch CourtAwardHistory CourtAwardRange CourtOffsetConsistency
open ReturnCapacity (sum distinct)
variable {K P : Type} [DecidableEq K] [DecidableEq P]

structure Episode (K P : Type) where
  hearing : Hearing K P
  terms : TariffFile K P
  cuts : List (Snapshot K P)

def span (e : Episode K P) := reviewDates e.hearing e.terms e.cuts

def Explains (e : Episode K P) (n : Nat) :=
  Witness PenaltyConsistency.court e.hearing.assessment (some n) ∧
    ∀ c ∈ e.cuts, c.explains e.hearing e.terms n

def endpoints : Option Awards → Nat × Nat
  | some (.interval l u) => (l,u)
  | _ => (1,0)

theorem one (e : Episode K P) (r : Option Awards)
    (valid : PenaltyConsistency.court.admissible e.hearing.assessment)
    (read : span e = .ok r) (n : Nat) :
    Explains e n ↔ (endpoints r).1 ≤ n ∧ n ≤ (endpoints r).2 := by
  unfold Explains
  rw [← awards_exact _ valid,← reviewDates_exact _ _ _ read n]
  cases r with
  | none => simp [endpoints]; omega
  | some v => cases v <;> simp [endpoints,Awards.admits] <;> omega

variable (ids : List K) (book : K → Episode K P) (total : Nat)

def Ready (currency : K) (reading : Penalty.MinimumUnitReading) :=
  distinct ids ∧ ∀ i ∈ ids,
    (book i).hearing.ref.episode = i ∧ (book i).hearing.currency = currency ∧
    (book i).hearing.assessment.reading = reading ∧ (book i).cuts ≠ [] ∧
    PenaltyConsistency.court.admissible (book i).hearing.assessment ∧
    ∃ r, span (book i) = .ok r

def bounds : Bounds K :=
  let pair := fun i => endpoints ((span (book i)).toOption.getD none)
  ⟨fun i => (pair i).1,fun i => (pair i).2⟩

def Joint (x : K → Nat) := sum x ids = total ∧ ∀ i ∈ ids, Explains (book i) (x i)

theorem fits {currency reading} (ok : Ready ids book currency reading) (x : K → Nat) :
    Fits ids (bounds book) x ↔ ∀ i ∈ ids, Explains (book i) (x i) := by
  have eq (i) (m : i ∈ ids) : Explains (book i) (x i) ↔
      (bounds book).low i ≤ x i ∧ x i ≤ (bounds book).high i := by
    obtain ⟨_,_,_,_,valid,r,read⟩ := ok.2 i m
    simp only [bounds,read,Except.toOption,Option.getD]
    exact one _ _ valid read _
  exact ⟨fun b i m => (eq i m).mpr (b i m),fun q i m => (eq i m).mp (q i m)⟩

theorem exact {currency reading} (ok : Ready ids book currency reading) :
    room ids total (bounds book) = true ↔ ∃ x, Joint ids book total x := by
  constructor
  · intro test
    obtain ⟨b,t⟩ := sufficient ids total ok.1 _ test
    exact ⟨_,t,(fits ids book ok _).mp b⟩
  · rintro ⟨x,t,h⟩
    exact necessary ids total _ _ ((fits ids book ok x).mpr h) t

theorem construct {currency reading} (ok : Ready ids book currency reading)
    (pass : room ids total (bounds book) = true) :
    Joint ids book total (choose ids total (bounds book)) := by
  obtain ⟨b,t⟩ := sufficient ids total ok.1 _ pass
  exact ⟨t,(fits ids book ok _).mp b⟩

variable (currency : K) (reading : Penalty.MinimumUnitReading)

def checked :=
  RedressRoster.once ids && ids.all fun i =>
    let e := book i
    let a := e.hearing.assessment
    decide (e.hearing.ref.episode = i ∧ e.hearing.currency = currency ∧ a.reading = reading) &&
      !e.cuts.isEmpty && decide (a.knownThrough.before a.cut = false ∧
        a.history.findings.review a.history.accrued.origin = .mayReduce) &&
      (span e).toOption.isSome

private theorem present {α β : Type} (x : Except α β) :
    x.toOption.isSome = true ↔ ∃ v, x = .ok v := by
  cases x <;> simp [Except.toOption]

private theorem nonempty {α : Type} (xs : List α) : (!xs.isEmpty) = true ↔ xs ≠ [] := by
  cases xs <;> simp [List.isEmpty]

theorem checked_iff :
    checked ids book currency reading = true ↔ Ready ids book currency reading := by
  simp only [checked,Ready,Bool.and_eq_true,RedressRoster.once_ok,List.all_eq_true,
    decide_eq_true_eq,nonempty,present,PenaltyConsistency.court,and_assoc]

def gaps := ids.filter fun i =>
  let a := (book i).hearing.assessment
  decide (awards a.history.accrued.amount a.history.floor a.reading = .openMinimum)

theorem gap_iff (ok : Ready ids book currency reading) (i : K) :
    i ∈ gaps ids book ↔ i ∈ ids ∧ Witness PenaltyConsistency.court (book i).hearing.assessment none := by
  simp only [gaps,List.mem_filter,decide_eq_true_eq]
  by_cases m : i ∈ ids
  · have valid := (ok.2 i m).2.2.2.2.1
    rw [← awards_exact _ valid]
    cases awards (book i).hearing.assessment.history.accrued.amount
      (book i).hearing.assessment.history.floor (book i).hearing.assessment.reading <;>
      simp [Awards.admits]
  · simp [m]

inductive Result (K : Type) where
  | invalid
  | unresolved (keys : List K)
  | conflict
  | assigned (x : K → Nat)

def audit : Result K :=
  if checked ids book currency reading then
    if (gaps ids book).isEmpty then
      if room ids total (bounds book) then .assigned (choose ids total (bounds book))
      else .conflict
    else .unresolved (gaps ids book)
  else .invalid

theorem conflict_iff :
    audit ids book total currency reading = .conflict ↔
      Ready ids book currency reading ∧ gaps ids book = [] ∧ ¬∃ x, Joint ids book total x := by
  unfold audit
  split
  · rename_i h
    have ok := (checked_iff ..).mp h
    rw [← exact ids book total ok]
    cases gaps ids book <;> cases room ids total (bounds book) <;> simp [ok,List.isEmpty]
  · rename_i h
    simp [mt (checked_iff ..).mpr h]

theorem assigned (x : K → Nat) (h : audit ids book total currency reading = .assigned x) :
    Ready ids book currency reading ∧ gaps ids book = [] ∧ Joint ids book total x := by
  unfold audit at h
  split at h
  · rename_i test
    have ok := (checked_iff ..).mp test
    split at h
    · rename_i clear
      split at h
      · rename_i pass
        cases h
        exact ⟨ok,by cases g : gaps ids book <;> simp [g,List.isEmpty] at clear ⊢,construct _ _ _ ok pass⟩
      · contradiction
    · contradiction
  · contradiction

theorem assigned_iff :
    (∃ x, audit ids book total currency reading = .assigned x) ↔
      Ready ids book currency reading ∧ ∃ x, Joint ids book total x := by
  constructor
  · rintro ⟨x,h⟩
    obtain ⟨ok,_,w⟩ := assigned _ _ _ _ _ _ h
    exact ⟨ok,x,w⟩
  · rintro ⟨ok,x,w⟩
    have clean : gaps ids book = [] := by
      cases g : gaps ids book with
      | nil => rfl
      | cons i rest =>
        have mem : i ∈ gaps ids book := by rw [g]; exact .head _
        obtain ⟨m,openCase⟩ := (gap_iff _ _ _ _ ok i).mp mem
        have valid := (ok.2 i m).2.2.2.2.1
        have noneOk := (awards_exact _ valid none).mpr openCase
        have someOk := (awards_exact _ valid _).mpr (w.2 i m).1
        simp only [Awards.admits] at noneOk someOk
        split at noneOk <;> simp_all
    have pass := (exact ids book total ok).mpr ⟨x,w⟩
    simp [audit,(checked_iff ..).mpr ok,clean,List.isEmpty,pass]

theorem invalid_iff :
    audit ids book total currency reading = .invalid ↔ ¬Ready ids book currency reading := by
  rw [← checked_iff]
  unfold audit
  split
  · rename_i h
    rw [h]
    split <;> try split
    all_goals simp
  · rename_i h
    simp [h]

theorem unresolved_iff (ks : List K) :
    audit ids book total currency reading = .unresolved ks ↔
      Ready ids book currency reading ∧ gaps ids book = ks ∧ ks ≠ [] := by
  rw [← checked_iff]
  unfold audit
  split
  · rename_i h
    cases gaps ids book with
    | nil =>
      cases room ids total (bounds book) <;> simp [h,List.isEmpty] <;> exact Eq.symm
    | cons i rest =>
      simp [h,List.isEmpty]
      exact fun eq => by rw [← eq]; simp
  · rename_i h
    simp [h]

end Obligations.Audit.AllocationEpisodes
