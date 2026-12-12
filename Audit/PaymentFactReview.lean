import Audit.ParagraphConflict
import Audit.ParagraphFieldSearch
import Audit.PaymentDirectionConsistency

namespace Obligations.Audit.PaymentFactReview
open Consistency Paragraphs ParagraphFields ParagraphFieldSearch PaymentDirectionConsistency
open PaymentConsistency PaymentDischargeConsistency PaymentAllocation

/-- Отдельная версия фактов имеет один идентификатор во всех ведомостях. -/
abbrev Observation := Facts → Amounts → (Account → Nat) → Bool

def check (a : Assessment History Unit) (f : Facts) (test : Observation) :
    Except Unresolved Bool := (report a f).map fun (s,out) => test f s out

theorem check_exact (a : Assessment History Unit) (clock : a.knownThrough.before a.cut = false)
    (f : Facts) (test : Observation) :
    check a f test = .ok true ↔ ∃ k s out, f.order a.cut.day = .ok k ∧
      Composition.Witness combined {a with history := {a.history with order := k}} (s,out) ∧
      test f s out = true := by
  constructor
  · intro h
    cases run : report a f with
    | error e => simp [check,run,Except.map] at h
    | ok row =>
      obtain ⟨s,out⟩ := row
      obtain ⟨k,order,w⟩ := (report_iff_witness a f clock s out).mp run
      exact ⟨k,s,out,order,w,by simpa [check,run,Except.map] using h⟩
  · rintro ⟨k,s,out,order,w,h⟩
    have run := (report_iff_witness a f clock s out).mpr ⟨k,order,w⟩
    simp [check,run,Except.map,h]

variable {I : Type} [DecidableEq I]

def rows (a : Assessment History Unit) (ids : List I) (facts : I → Facts)
    (tests : Paragraph → Observation) (p : Paragraph) : List (Report Unit (fun _ => I)) :=
  (ids.filter fun i => match check a (facts i) (tests p) with
    | .ok true => true
    | _ => false).map fun i _ => some i

private theorem fits (a : Assessment History Unit) (ids : List I) (facts : I → Facts)
    (tests : Paragraph → Observation) (p : Paragraph) (o : Unit → I) :
    (∃ r ∈ rows a ids facts tests p, extendsReport o r) ↔
      o () ∈ ids ∧ check a (facts (o ())) (tests p) = .ok true := by
  have passed (v : Except Unresolved Bool) :
      (match v with | .ok true => true | _ => false) = true ↔ v = .ok true := by
    cases v with
    | error => simp
    | ok b => cases b <;> simp
  constructor
  · rintro ⟨r,hr,h⟩
    obtain ⟨i,hi,rfl⟩ := List.mem_map.mp hr
    rw [h () i rfl]
    obtain ⟨mem,pass⟩ := List.mem_filter.mp hi
    exact ⟨mem,(passed _).mp pass⟩
  · rintro ⟨hi,h⟩
    exact ⟨_,List.mem_map.mpr ⟨_,List.mem_filter.mpr ⟨hi,(passed _).mpr h⟩,rfl⟩,
      by rintro ⟨⟩ v eq; exact Option.some.inj eq⟩

/-- Успешный поиск выдаёт версию фактов, для которой одна проводка
объясняет сразу все показания. Допустимость отдельных очередностей
заранее не требуется. Пустое множество версий допускается. -/
theorem registry_exact (a : Assessment History Unit) (clock : a.knownThrough.before a.cut = false)
    (ids : List I) (facts : I → Facts) (tests : Paragraph → Observation)
    (base : Report Unit (fun _ => I)) (fallback : I) :
    (∃ b, b ∈ survivors [()] (rows a ids facts tests) base) ↔
      ∃ i ∈ ids, extendsReport (fun _ => i) base ∧ ∃ k s out,
        (facts i).order a.cut.day = .ok k ∧
        Composition.Witness combined {a with history := {a.history with order := k}} (s,out) ∧
        ∀ p, tests p (facts i) s out = true := by
  rw [existence_exact [()] (by simp) _ _ (fun _ => fallback)]
  constructor
  · rintro ⟨o,hb,all⟩
    obtain ⟨hi,h⟩ := (fits ..).mp (all ⟨.performance,14⟩)
    obtain ⟨k,s,out,order,w,_⟩ := (check_exact a clock _ _).mp h
    refine ⟨o (),hi,hb,k,s,out,order,w,fun p => ?_⟩
    have run := (report_iff_witness a _ clock s out).mpr ⟨k,order,w⟩
    have pass := ((fits ..).mp (all p)).2
    simpa [check,run,Except.map] using pass
  · rintro ⟨i,hi,hb,k,s,out,order,w,pass⟩
    exact ⟨fun _ => i,hb,fun p => (fits ..).mpr ⟨hi,
      (check_exact a clock _ _).mpr ⟨k,s,out,order,w,pass p⟩⟩⟩

/-- Для просмотра дела проводка вычисляется один раз на версию. Ошибка
расчёта сохраняет причину, а успешный расчёт перечисляет все расхождения. -/
def disagreements (a : Assessment History Unit) (f : Facts) (tests : Paragraph → Observation) :
    Except Unresolved (List Paragraph) :=
  (report a f).map fun (s,out) => ParagraphReview.paragraphs.filter fun p => !tests p f s out

theorem disagreements_at (a : Assessment History Unit) (f : Facts) (tests : Paragraph → Observation)
    (ps : List Paragraph) (run : disagreements a f tests = .ok ps) (p : Paragraph) :
    p ∈ ps ↔ check a f (tests p) = .ok false := by
  cases h : report a f with
  | error e => simp [disagreements,h,Except.map] at run
  | ok so =>
    obtain ⟨s,out⟩ := so
    simp [disagreements,h,Except.map] at run
    subst ps
    simp [check,h,Except.map,List.mem_filter,ParagraphReview.covers]

theorem disagreements_error (a : Assessment History Unit) (f : Facts) (tests : Paragraph → Observation)
    (e : Unresolved) : disagreements a f tests = .error e ↔ report a f = .error e := by
  cases h : report a f <;> simp [disagreements,h,Except.map]

/-- Пока у версии нет проводки, дело хранит причину неопределённости.
Для вычислимой проводки возвращается первое расходящееся показание. -/
def verdict (a : Assessment History Unit) (f : Facts) (tests : Paragraph → Observation) :
    Except Unresolved (Option Paragraph) := (disagreements a f tests).map List.head?

theorem verdict_clear (a : Assessment History Unit) (f : Facts) (tests : Paragraph → Observation) :
    verdict a f tests = .ok none ↔ ∀ p, check a f (tests p) = .ok true := by
  cases h : report a f with
  | error e =>
    constructor
    · simp [verdict,disagreements,h,Except.map]
    · intro all
      have := all ⟨.performance,14⟩
      simp [check,h,Except.map] at this
  | ok so =>
    obtain ⟨s,out⟩ := so
    let bad := ParagraphReview.paragraphs.filter fun p => !tests p f s out
    have mem (p : Paragraph) : p ∈ bad ↔ tests p f s out = false := by
      simp [bad,List.mem_filter,ParagraphReview.covers]
    change ((report a f).map _).map _ = _ ↔ _
    simp only [h,Except.map,Except.ok.injEq,check]
    change bad.head? = none ↔ ∀ p, tests p f s out = true
    cases hb : bad with
    | nil =>
      simp only [List.head?]
      refine ⟨fun _ p => ?_,fun _ => trivial⟩
      cases ht : tests p f s out with
      | true => rfl
      | false => have missing := (mem p).mpr ht; rw [hb] at missing; contradiction
    | cons q qs =>
      constructor
      · intro no; contradiction
      · intro all
        have no := (mem q).mp (hb ▸ List.Mem.head _)
        rw [all] at no
        contradiction

theorem clear_version_iff_search (a : Assessment History Unit) (ids : List I) (facts : I → Facts)
    (tests : Paragraph → Observation) (base : Report Unit (fun _ => I)) (fallback : I) :
    (∃ b, b ∈ survivors [()] (rows a ids facts tests) base) ↔
      ∃ i ∈ ids, extendsReport (fun _ => i) base ∧ verdict a (facts i) tests = .ok none := by
  rw [existence_exact [()] (by simp) _ _ (fun _ => fallback)]
  constructor
  · rintro ⟨o,hb,all⟩
    exact ⟨_,((fits ..).mp (all ⟨.performance,14⟩)).1,hb,
      (verdict_clear ..).mpr (fun p => ((fits ..).mp (all p)).2)⟩
  · rintro ⟨i,hi,hb,ok⟩
    exact ⟨fun _ => i,hb,fun p => (fits ..).mpr ⟨hi,(verdict_clear ..).mp ok p⟩⟩

/-- Факты, проверяемые по документу без вычисления сумм, могут исключить
версию даже при неразрешимом расчёте. -/
def partialCheck (a : Assessment History Unit) (f : Facts) (document : Paragraph → Facts → Bool)
    (tests : Paragraph → Observation) (p : Paragraph) : Option Bool :=
  if document p f then
    match check a f (tests p) with
    | .error _ => none
    | .ok b => some b
  else some false

theorem version_remaining (a : Assessment History Unit) (clock : a.knownThrough.before a.cut = false)
    (f : Facts) (document : Paragraph → Facts → Bool) (tests : Paragraph → Observation) :
    (∀ p, partialCheck a f document tests p ≠ some false) ↔
      (∀ p, document p f = true) ∧ ((∃ e, report a f = .error e) ∨
        ∃ k s out, f.order a.cut.day = .ok k ∧
          Composition.Witness combined {a with history := {a.history with order := k}} (s,out) ∧
          ∀ p, tests p f s out = true) := by
  constructor
  · intro live
    have factsPass (p : Paragraph) : document p f = true := by
      cases eq : document p f with
      | false => exact False.elim (live p (by simp [partialCheck,eq]))
      | true => rfl
    refine ⟨factsPass,?_⟩
    cases run : report a f with
    | error e => exact Or.inl ⟨_,rfl⟩
    | ok row =>
      obtain ⟨s,out⟩ := row
      obtain ⟨k,order,w⟩ := (report_iff_witness a f clock s out).mp run
      refine Or.inr ⟨k,s,out,order,w,fun p => ?_⟩
      cases eq : tests p f s out with
      | false => exact False.elim (live p (by simp [partialCheck,factsPass,check,run,Except.map,eq]))
      | true => rfl
  · rintro ⟨docs,⟨e,run⟩ | ⟨k,s,out,order,w,pass⟩⟩
    · simp [partialCheck,docs,check,run,Except.map]
    · have run := (report_iff_witness a _ clock s out).mpr ⟨k,order,w⟩
      simp [partialCheck,docs,check,run,Except.map,pass]

/-- Набор противоречащих показаний ищется только среди предъявленных версий. -/
def conflict (a : Assessment History Unit) (ids : List I) (facts : I → Facts)
    (document : Paragraph → Facts → Bool) (tests : Paragraph → Observation) :=
  ParagraphConflict.core ids (fun i => partialCheck a (facts i) document tests)

theorem no_core_exact (a : Assessment History Unit) (clock : a.knownThrough.before a.cut = false)
    (ids : List I) (facts : I → Facts) (document : Paragraph → Facts → Bool)
    (tests : Paragraph → Observation) :
    conflict a ids facts document tests = none ↔
      ∃ i ∈ ids, (∀ p, document p (facts i) = true) ∧
        ((∃ e, report a (facts i) = .error e) ∨ ∃ k s out, (facts i).order a.cut.day = .ok k ∧
          Composition.Witness combined {a with history := {a.history with order := k}} (s,out) ∧
          ∀ p, tests p (facts i) s out = true) := by
  rw [conflict,ParagraphConflict.core_none]
  apply exists_congr
  intro i
  rw [ParagraphReview.remaining_exact,version_remaining a clock]

theorem core_evidence (a : Assessment History Unit) (ids : List I) (facts : I → Facts)
    (document : Paragraph → Facts → Bool) (tests : Paragraph → Observation)
    (found : conflict a ids facts document tests = some ps) :
    (∀ i ∈ ids, ∃ p ∈ ps, document p (facts i) = false ∨ check a (facts i) (tests p) = .ok false) ∧
      ∀ p ∈ ps, ∃ i ∈ ids, ∀ q ∈ ps, q ≠ p →
        document q (facts i) = true ∧ check a (facts i) (tests q) ≠ .ok false := by
  obtain ⟨exclude,essential⟩ := ParagraphConflict.core_spec ids _ found
  have bad (i : I) (p : Paragraph) : partialCheck a (facts i) document tests p = some false ↔
      document p (facts i) = false ∨ check a (facts i) (tests p) = .ok false := by
    cases hd : document p (facts i) <;> cases h : check a (facts i) (tests p) with
    | error => simp [partialCheck,hd,h]
    | ok b => cases b <;> simp [partialCheck,hd,h]
  constructor
  · intro i hi
    obtain ⟨p,hp,h⟩ := exclude i hi
    exact ⟨p,hp,(bad i p).mp h⟩
  · intro p hp
    obtain ⟨i,hi,rest⟩ := essential p hp
    refine ⟨i,hi,fun q hq diff => ?_⟩
    have ok := fun h => rest q hq diff ((bad i q).mpr h)
    cases h : document q (facts i) <;> simp_all

/-- Если поиск общей проводки исчерпан, отсутствие ядра означает ровно
наличие версии с конкретной причиной неопределённости, прошедшей все
независимые документальные проверки. -/
theorem gap_after_search (a : Assessment History Unit) (clock : a.knownThrough.before a.cut = false)
    (ids : List I) (facts : I → Facts) (document : Paragraph → Facts → Bool)
    (tests : Paragraph → Observation) (fallback : I)
    (empty : ¬ ∃ b, b ∈ survivors [()] (rows a ids facts
      (fun p f s out => document p f && tests p f s out)) (fun _ => none)) :
    conflict a ids facts document tests = none ↔
      ∃ i ∈ ids, (∀ p, document p (facts i) = true) ∧ ∃ e, report a (facts i) = .error e := by
  rw [no_core_exact a clock]
  constructor
  · rintro ⟨i,hi,docs,gap | ⟨k,s,out,order,w,pass⟩⟩
    · exact ⟨i,hi,docs,gap⟩
    · apply False.elim
      apply empty
      apply (registry_exact a clock ids facts _ _ fallback).mpr
      exact ⟨i,hi,by simp [extendsReport],k,s,out,order,w,fun p => by simp [docs,pass]⟩
  · rintro ⟨i,hi,docs,gap⟩
    exact ⟨i,hi,docs,Or.inl gap⟩

private def file : Assessment History Unit := ⟨⟨⟨100,90⟩,150,.only .first⟩,⟨6,0⟩,⟨6,0⟩,()⟩
private def versions : Bool → Facts
  | false => ⟨.dated 4 8,.unsecured,.unsecured,fun _ => false,.atPayment .first⟩
  | true => ⟨.dated 4 8,.unsecured,.unsecured,fun _ => false,.promptlyAfter .first⟩

/-- Искусственная проверка двух противоречащих записей о времени назначения.
Обе версии дают те же суммы и ту же очередность. -/
private def inconsistentDates : Paragraph → Observation
  | ⟨.performance,⟨14,_⟩⟩ => fun f _ _ => match f.direction with | .atPayment _ => true | _ => false
  | ⟨.termination,⟨1,_⟩⟩ => fun f _ _ => match f.direction with | .promptlyAfter _ => true | _ => false
  | _ => fun _ _ _ => true

#guard (survivors [()] (rows file [false,true] versions inconsistentDates) (fun _ => none)).isEmpty
#guard (survivors [()] (rows file [false,true] versions (fun _ _ _ out => out .unapplied == 50))
  (fun _ => none)).map (fun r => r ()) == [some false,some true]

example : disagreements file (versions false) inconsistentDates = .ok [⟨.termination,1⟩] ∧
    disagreements file (versions true) inconsistentDates = .ok [⟨.performance,14⟩] ∧
    disagreements file {(versions true) with timing := .dated 4 4,direction := .absent}
      inconsistentDates = .error .fractionalUnit := by exact ⟨rfl,rfl,rfl⟩

private def mixedVersions : Option Bool → Facts
  | some id => versions id
  | none => {versions false with timing := .dated 4 4,direction := .absent}

/-- Независимый документ указывает, что должник назвал долг. -/
private def designationDocument : Paragraph → Facts → Bool
  | ⟨.performance,⟨14,_⟩⟩ => fun f => match f.direction with | .absent => false | _ => true
  | _ => fun _ => true

private def mixedIds : List (Option Bool) := [some false,some true,none]

#guard (conflict file mixedIds mixedVersions (fun _ _ => true) inconsistentDates).isNone
#guard (conflict file mixedIds mixedVersions designationDocument inconsistentDates).map List.length == some 2
#guard (conflict file [none] mixedVersions designationDocument inconsistentDates).map List.length == some 1
#guard (conflict file [] mixedVersions designationDocument inconsistentDates).map List.length == some 0
#guard (survivors [()] (rows file mixedIds mixedVersions inconsistentDates) (fun _ => none)).isEmpty

end Obligations.Audit.PaymentFactReview
