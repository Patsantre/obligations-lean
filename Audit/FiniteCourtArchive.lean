import Audit.FiniteCharacter
import Audit.CourtAwardRange

namespace Obligations.Audit.FiniteCourtArchive
open Consistency PenaltyConsistency CourtOffsetConsistency CourtAwardRange FiniteCharacter

variable {I K P : Type} [DecidableEq K] [DecidableEq P]

/-- Наша реконструкция для нескольких выписок об одном судебном решении.
Идентификатор включает акт и полный ключ эпизода. Чтение и даты едины. -/
structure Record (K P : Type) where
  judgment : K
  review : CourtHistory
  losses : OffsetDamagesConsistency.History K P

abbrev Key (K P : Type) := K × Damages.Ref K P
abbrev Ledger (K P : Type) := Key K P → Outcome
abbrev Input (I K P : Type) := Assessment (I → Record K P) Penalty.MinimumUnitReading

def key (r : Record K P) : Key K P := (r.judgment,r.losses.file.ref)

def view (a : Input I K P) (i : I) : Assessment CourtHistory Penalty.MinimumUnitReading :=
  ⟨(a.history i).review,a.cut,a.knownThrough,a.reading⟩

def valid (a : Input I K P) :=
  (∀ i, court.admissible (view a i) ∧ (OffsetDamagesConsistency.model K P).admissible
    (settlement (view a i) (a.history i).losses 0)) ∧
  ∀ i j, key (a.history i) = key (a.history j) →
    (a.history i).losses.file.market.currency = (a.history j).losses.file.market.currency

private def through : Nat → List Nat
  | 0 => [0]
  | n+1 => (n+1) :: through n

private theorem mem_through (m n : Nat) : m ∈ through n ↔ m ≤ n := by
  induction n with
  | zero => simp [through,List.mem_cons]
  | succ n ih => simp only [through,List.mem_cons,ih]; omega

def candidate (a : Input I K P) (i : I) (n : Nat) : Option Outcome :=
  let v := view a i
  match awards v.history.accrued.amount v.history.floor v.reading with
  | .openMinimum => none
  | .interval l h =>
    if l ≤ n ∧ n ≤ h then
      match balances v (a.history i).losses n with
      | (.ok p,.ok d) => some (.settled n p d)
      | _ => none
    else none

def choices (a : Input I K P) (i : I) : List Outcome :=
  let v := view a i
  match awards v.history.accrued.amount v.history.floor v.reading with
  | .openMinimum => [.openMinimum]
  | .interval _ h => (through h).bind fun n => (candidate a i n).toList

private theorem candidate_exact (a : Input I K P) (i : I) (n : Nat) (o : Outcome) :
    o ∈ (candidate a i n).toList ↔
      ∃ p d, o = .settled n p d ∧
        (awards (view a i).history.accrued.amount (view a i).history.floor a.reading).admits (some n) ∧
        balances (view a i) (a.history i).losses n = (.ok p,.ok d) := by
  let v := view a i
  change _ ↔ ∃ p d, o = .settled n p d ∧
    (awards v.history.accrued.amount v.history.floor v.reading).admits (some n) ∧
    balances v (a.history i).losses n = (.ok p,.ok d)
  cases range : awards v.history.accrued.amount v.history.floor v.reading with
  | openMinimum => simp [candidate,range,Awards.admits,Option.toList]
  | interval l h =>
    cases b : balances v (a.history i).losses n with
    | mk x y =>
      by_cases good : l ≤ n ∧ n ≤ h <;> cases x <;> cases y <;>
        simp [candidate,range,b,good,Option.toList,List.mem_cons,Awards.admits]

      exact ⟨fun h => ⟨_,h,rfl⟩,fun ⟨_,h,eq⟩ => eq.symm ▸ h⟩

theorem choices_exact (a : Input I K P) (ok : valid a) (i : I) (o : Outcome) :
    o ∈ choices a i ↔ fits (view a i) (a.history i).losses o := by
  obtain ⟨review,ledger⟩ := ok.1 i
  let v := view a i
  have reading : a.reading = v.reading := rfl
  cases range : awards v.history.accrued.amount v.history.floor v.reading with
  | openMinimum =>
    cases o with
    | openMinimum => rw [open_exact _ _ review]; simp [choices,range,Awards.admits,List.mem_cons]
    | settled n p d => rw [settled_exact _ _ review ledger]; simp [choices,range,Awards.admits,List.mem_cons]
  | interval l h =>
    simp only [choices,range,Composition.member_bind,mem_through,candidate_exact,reading,Awards.admits]
    cases o with
    | openMinimum => rw [open_exact _ _ review]; simp [range,Awards.admits]
    | settled n p d =>
      rw [settled_exact _ _ review ledger]
      simp only [range,Awards.admits]
      constructor
      · rintro ⟨_,_,_,_,eq,bounds,b⟩
        cases eq
        exact ⟨bounds,b⟩
      · exact fun ⟨bounds,b⟩ => ⟨n,bounds.2,p,d,rfl,bounds,b⟩

def explains (a : Input I K P) (i : I) (o : Ledger K P) :=
  fits (view a i) (a.history i).losses (o (key (a.history i)))

def tests (a : Input I K P) (ok : valid a) (i : I) :
    Tests (K := Key K P) (V := fun _ => Outcome) (explains a i) := by
  let row : Outcome → ParagraphFields.Report (Key K P) (fun _ => Outcome) :=
    fun x k => if k = key (a.history i) then some x else none
  apply single _ ((choices a i).map row)
  intro o
  rw [explains,← choices_exact a ok]
  constructor
  · intro h
    refine ⟨_,List.mem_map.mpr ⟨_,h,rfl⟩,?_⟩
    intro k x eq
    by_cases same : k = key (a.history i)
    · subst k; simpa [row] using eq
    · simp [row,same] at eq
  · rintro ⟨r,mem,ext⟩
    obtain ⟨x,h,rfl⟩ := List.mem_map.mp mem
    rw [ext (key (a.history i)) x (by simp [row])]
    exact h

/-- Индекс для проекции результата задаётся до чтения истории.
Активен ровно один ключ на каждую запись. -/
def applications (I K P : Type) [DecidableEq K] [DecidableEq P] :
    ParagraphSources.Applications (I × Key K P) (I → Record K P) Penalty.MinimumUnitReading (Ledger K P) :=
  ⟨fun _ => ⟨.security,4⟩,fun i =>
    { Family.part court ⟨fun h => (h i.1).review,id⟩ (fun o => (o i.2).award) with
      applies := fun a => i.2 = key (a.history i.1) },fun _ => .direct⟩

def accounting (a : Input I K P) (o : Ledger K P) : Prop :=
  ∀ i, match o (key (a.history i)) with
    | .openMinimum => court.gap (view a i) ()
    | .settled n p d => Composition.Witness (OffsetDamagesConsistency.model K P)
        (settlement (view a i) (a.history i).losses n) (p,d)

def archive (I K P : Type) [DecidableEq K] [DecidableEq P] :=
  Family.model (applications I K P).atParagraph valid accounting

theorem archive_iff (a : Input I K P) (o : Ledger K P) :
    Composition.Witness (archive I K P) a o ↔ ∀ i, explains a i o := by
  rw [archive,(applications I K P).witness_iff,Family.witness_iff]
  constructor
  · rintro ⟨books,all⟩ i
    exact ⟨all (i,key (a.history i)) rfl,books i⟩
  · intro h
    refine ⟨fun i => (h i).2,?_⟩
    rintro ⟨i,k⟩ same
    change k = key (a.history i) at same
    subst k
    exact (h i).1

def supported (a : Input I K P) (ids : List I) (i : I) (x : Outcome) : Bool :=
  ids.all fun j => key (a.history j) != key (a.history i) || decide (x ∈ choices a j)

def disagreements (a : Input I K P) (ids : List I) :=
  ids.filter fun i => !(choices a i).any (supported a ids i)

theorem clear_iff (a : Input I K P) (ok : valid a) (ids : List I) :
    disagreements a ids = [] ↔ ∃ o, ∀ i ∈ ids, explains a i o := by
  have clear : disagreements a ids = [] ↔ ∀ i ∈ ids, ∃ x ∈ choices a i, supported a ids i x = true := by
    constructor
    · intro h i hi
      apply List.any_eq_true.mp
      cases eq : (choices a i).any (supported a ids i) with
      | true => rfl
      | false =>
        have bad : i ∈ disagreements a ids := List.mem_filter.mpr ⟨hi,by simp [eq]⟩
        rw [h] at bad
        cases bad
    · intro all
      cases h : disagreements a ids with
      | nil => rfl
      | cons i t =>
        have mem : i ∈ disagreements a ids := h ▸ List.Mem.head _
        obtain ⟨inside,bad⟩ := List.mem_filter.mp mem
        simp [List.any_eq_true.mpr (all i inside)] at bad
  rw [clear]
  constructor
  · intro all
    let used := fun k => ∃ i ∈ ids, key (a.history i) = k
    letI : ∀ k, Decidable (used k) := fun _ => Classical.propDecidable _
    have common (k) (h : used k) : ∃ x, ∀ j ∈ ids, key (a.history j) = k → x ∈ choices a j := by
      obtain ⟨i,hi,rfl⟩ := h
      obtain ⟨x,_,holds⟩ := all i hi
      refine ⟨x,?_⟩
      intro j hj same
      have read := List.all_eq_true.mp holds j hj
      simpa [same] using read
    let o : Ledger K P := fun k => if h : used k then (common k h).choose else .openMinimum
    refine ⟨o,?_⟩
    intro i hi
    have h : used (key (a.history i)) := ⟨i,hi,rfl⟩
    apply (choices_exact a ok i _).mp
    simp only [o,dif_pos h]
    exact (common _ h).choose_spec i hi rfl
  · rintro ⟨o,all⟩ i hi
    refine ⟨_,(choices_exact a ok i _).mpr (all i hi),List.all_eq_true.mpr ?_⟩
    intro j hj
    by_cases same : key (a.history j) = key (a.history i)
    · have h := (choices_exact a ok j _).mpr (all j hj)
      rw [same] at h
      simp [same,h]
    · simp [same]

theorem archive_exact (a : Input I K P) (ok : valid a) :
    (∃ o, Composition.Witness (archive I K P) a o) ↔ ∀ ids, disagreements a ids = [] := by
  simp only [archive_iff,clear_iff a ok]
  exact compact (explains a) (tests a ok)

theorem finite_obstruction (a : Input I K P) (ok : valid a) :
    (¬ ∃ o, Composition.Witness (archive I K P) a o) ↔
      ∃ ids i, i ∈ disagreements a ids ∧
        ∀ x ∈ choices a i, ∃ j ∈ ids, key (a.history j) = key (a.history i) ∧ x ∉ choices a j := by
  rw [archive_exact a ok]
  constructor
  · intro bad
    have nonempty : ∃ ids, disagreements a ids ≠ [] :=
      Classical.byContradiction fun no => bad fun ids => Classical.byContradiction fun h => no ⟨ids,h⟩
    obtain ⟨ids,h⟩ := nonempty
    have member : ∃ i, i ∈ disagreements a ids := by
      cases eq : disagreements a ids with
      | nil => exact False.elim (h eq)
      | cons i t => exact ⟨i,.head _⟩
    obtain ⟨i,hi⟩ := member
    refine ⟨ids,i,hi,?_⟩
    intro x hx
    apply Classical.byContradiction
    intro no
    have all : supported a ids i x = true := by
      apply List.all_eq_true.mpr
      intro j hj
      by_cases same : key (a.history j) = key (a.history i)
      · have kept : x ∈ choices a j := Classical.byContradiction fun lost => no ⟨j,hj,same,lost⟩
        simp [same,kept]
      · simp [same]
    have empty := (List.mem_filter.mp hi).2
    simp [List.any_eq_true.mpr (show ∃ y ∈ choices a i, supported a ids i y = true from ⟨x,hx,all⟩)] at empty
  · rintro ⟨ids,i,mem,_⟩ clear
    rw [clear ids] at mem
    cases mem

/-- При совпадении первичных данных основания для снижения могут быть
доказаны разными документами. Совпадение судебного решения не постулируется. -/
def shared (a : Input I K P) :=
  valid a ∧ ∀ i j, key (a.history i) = key (a.history j) →
    (a.history i).review.accrued.amount = (a.history j).review.accrued.amount ∧
    (a.history i).review.floor = (a.history j).review.floor ∧
    (a.history i).losses.file = (a.history j).losses.file

theorem transfer (a : Input I K P) (same : shared a) (i j : I)
    (eq : key (a.history i) = key (a.history j)) (x : Outcome) :
    fits (view a i) (a.history i).losses x ↔ fits (view a j) (a.history j).losses x := by
  obtain ⟨amount,floor,file⟩ := same.2 i j eq
  have v := same.1.1
  cases x with
  | openMinimum =>
    rw [open_exact _ _ (v i).1,open_exact _ _ (v j).1]
    simp only [view,amount,floor]
  | settled n p d =>
    rw [settled_exact _ _ (v i).1 (v i).2,settled_exact _ _ (v j).1 (v j).2]
    simp only [balances,view,amount,floor,file]

def common (I K P : Type) [DecidableEq K] [DecidableEq P] :=
  {archive I K P with admissible := shared}

theorem common_realizable : JointlyRealizable (common I K P) := by
  intro a same
  apply (archive_exact a same.1).mpr
  intro ids
  cases eq : disagreements a ids with
  | nil => rfl
  | cons i t =>
    have mem : i ∈ disagreements a ids := eq ▸ List.Mem.head _
    have empty := (List.mem_filter.mp mem).2
    obtain ⟨review,ledger⟩ := same.1.1 i
    obtain ⟨x,fit⟩ := jointly_settled (view a i) (a.history i).losses review ledger
    have all : (choices a i).any (supported a ids i) = true := by
      refine List.any_eq_true.mpr ⟨x,(choices_exact a same.1 i x).mpr fit,List.all_eq_true.mpr ?_⟩
      intro j _
      by_cases h : key (a.history j) = key (a.history i)
      · have inside := (choices_exact a same.1 j x).mpr ((transfer a same i j h.symm x).mp fit)
        simp [inside,h]
      · simp [h]
    simp [all] at empty

theorem registered_outcomes (a : Input I K P) (o : Ledger K P)
    (joint : Composition.Witness (archive I K P) a o) (i : I) :
    Paragraphs.Specializes court (Paragraphs.entry ⟨.security,4⟩).statement ∧
    Paragraphs.Specializes (OffsetDamagesConsistency.model K P) (Paragraphs.entry ⟨.liability,2⟩).statement ∧
    fits (view a i) (a.history i).losses (o (key (a.history i))) :=
  ⟨(registered (K := K) (P := P)).1,registered.2,(archive_iff a o).mp joint i⟩

namespace Example
private def day : Surety.Moment := ⟨10,0⟩
private def losses : OffsetDamagesConsistency.History String String :=
  let f : Damages.File String String := {
    ref := ⟨"продажа","передача","просрочка","продавец","покупатель",day⟩
    market := {place := "Москва", currency := "рубль"}
    heads := []
    completeThrough := day }
  ⟨f,0,⟨0,0,0,0⟩,[],[],[]⟩

private def record (amount : Nat) : Record String String :=
  ⟨"акт 1",⟨⟨.contract,amount⟩,
    { debtor := .other, courtRaisedAndDiscussed := true, clearlyDisproportionate := true },0⟩,losses⟩

private def sample (reading : Penalty.MinimumUnitReading) : Input Nat String String :=
  ⟨fun i => record (if i = 0 then 1 else 2),day,day,reading⟩

private theorem ready (reading) : valid (sample reading) :=
  ⟨fun _ => ⟨⟨rfl,rfl⟩,rfl,rfl,rfl,rfl,rfl,rfl⟩,fun _ _ _ => rfl⟩

/-- Версии начисления различны. Проверяется только совместимость выводов
о решении и остатках. Источники начисления требуют отдельной сверки. -/
theorem book_conflict :
    choices (sample .bookGap) 0 = [.openMinimum] ∧
    choices (sample .bookGap) 1 = [.settled 1 1 0] ∧
    disagreements (sample .bookGap) [0,1] = [0,1] ∧
    ¬ ∃ o, Composition.Witness (archive Nat String String) (sample .bookGap) o := by
  refine ⟨rfl,rfl,rfl,fun w => ?_⟩
  have bad := (archive_exact _ (ready .bookGap)).mp w [0,1]
  change [0,1] = ([] : List Nat) at bad
  cases bad

theorem reconstruction :
    Composition.Witness (archive Nat String String) (sample .keepMinimum)
      (fun _ => .settled 1 1 0) := by
  apply (archive_iff ..).mpr
  intro i
  apply (choices_exact _ (ready .keepMinimum) i _).mp
  cases i <;> exact .head _

theorem uniform_gap :
    let a : Input Nat String String := ⟨fun _ => record 1,day,day,.bookGap⟩
    shared a ∧ (∃ o, Composition.Witness (archive Nat String String) a o) ∧
    ∀ o, Composition.Witness (archive Nat String String) a o →
      ∀ i, o (key (a.history i)) = .openMinimum := by
  intro a
  have h : shared a :=
    ⟨⟨fun _ => ⟨⟨rfl,rfl⟩,rfl,rfl,rfl,rfl,rfl,rfl⟩,fun _ _ _ => rfl⟩,
      fun _ _ _ => ⟨rfl,rfl,rfl⟩⟩
  refine ⟨h,common_realizable a h,?_⟩
  intro o w i
  exact minimum_stays_open _ _ (h.1.1 i).1 ⟨rfl,rfl,rfl⟩ ((archive_iff a o).mp w i)

end Example
end Obligations.Audit.FiniteCourtArchive
