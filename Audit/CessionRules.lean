import Audit.CessionJournal
import Audit.BookPointClaimsTitle
import Audit.BookAssignedTests
import Audit.BookOffsetTests

/-!
Локальные положения книги в деле. Здесь нет предположения об успехе assess.
Проверка условий, принадлежность доли и доступность встречного долга имеют
разные основания. Единичный пример на границе переносится только на
требование до востребования с одновременным возникновением основания и долга.
-/
namespace Obligations.Audit.Cession
open Surety (Moment)
open AssignedSetoff (Reading)
open ClaimTransfer
set_option maxRecDepth 8192
set_option maxHeartbeats 2000000

def missing (j : Journal) := j.specialConsent && !j.consent
def breach (j : Journal) := j.covenant && !j.consent
def permitted (j : Journal) := !j.lawBan && !missing j
def compliant (j : Journal) := permitted j && !breach j
def grant (j : Journal) := if permitted j then j.share else 0

def reviewResult (j : Journal) : Admission.Review Nat :=
  let absent := if missing j then [debtor] else []
  ⟨j.lawBan,if j.specialConsent then [debtor] else [],absent,absent,
    if missing j then .barsTransfer else .ordinary,breach j,0⟩

theorem review_exact (a : Input) (h : Admissible a) :
    (admission a).review a.cut = .ok (reviewResult a.history) := by
  obtain ⟨⟨face,paid,share,counter,cap,t,sender,receipt,learned,law,special,covenant,consent⟩,
    cut,seen,mode⟩ := a
  have e : cut = day 20 := h.cut
  subst cut
  cases law <;> cases special <;> cases covenant <;> cases consent <;> rfl

/-- 4.7/1. Вывод об исполнении условий самой сделки, отдельно от титула. -/
theorem requirements_exact (a : Input) (h : Admissible a) (v : Admission.Review Nat)
    (run : (admission a).review a.cut = .ok v) :
    v.approvalsAndCovenantsMet = compliant a.history := by
  rw [review_exact a h] at run
  have e := Except.ok.inj run
  subst v
  apply Bool.eq_iff_iff.mpr
  rw [BookPointClaims.requirements]
  cases hm : missing a.history <;>
    simp [reviewResult,hm,compliant,permitted,and_assoc]

def reviewedMove (j : Journal) (v : Admission.Review Nat) :=
  {proposal j with approvalEffect := v.approvalEffect}

def remainder (j : Journal) : Claim String Nat Setoff.Subject :=
  ⟨right,debtor,seller,unit,j.face-j.paid,true,.ordinary⟩

def terms (j : Journal) : Terms :=
  {assignmentForbidden := j.lawBan, contractualRestriction := j.covenant,
   absentStatutoryConsent := if j.specialConsent then some .noTransfer else none}

theorem title_exact (a : Input) (h : Admissible a) :
    (reviewedMove a.history (reviewResult a.history)).atTime (remainder a.history)
      (terms a.history) a.cut =
        .ok (if permitted a.history then .passed else .lawProhibits) := by
  have pos : a.history.face - a.history.paid ≠ 0 := by have := h.part; omega
  rw [h.cut]
  unfold remainder
  generalize he : a.history.face - a.history.paid = n
  rw [he] at pos
  cases n with
  | zero => contradiction
  | succ n =>
    generalize a.history = j
    obtain ⟨_,_,_,_,_,_,_,_,_,law,special,covenant,consent⟩ := j
    cases law <;> cases special <;> cases covenant <;> cases consent <;> rfl

theorem division_exact (a : Input) (h : Admissible a) :
    (admission a).ledger.scope.divide (remainder a.history).quantity true
      (proposal a.history).consented = .ok ⟨a.history.share,false⟩ := by
  have less : a.history.share < a.history.face - a.history.paid := by have := h.part; omega
  have pos := h.positive
  simp [admission,Scope.divide,Portion.resolve,bind,Except.bind,pure,Except.pure,
    remainder,Nat.min_eq_left (Nat.le_of_lt less),Nat.ne_of_lt less,Nat.ne_of_gt pos]

/-- Версия w заполняет только недоступные на дату среза сведения о вручении. -/
def received (a : Input) (w : Bool) := (visible a).getD w

def boundary (j : Journal) (delivered : Bool) : Option Moment :=
  if delivered && j.sender != .other then some (day 10) else none

def stamp (s : NoticeState) : Option Moment :=
  if s == .absent then none else some (day 10)

/-- 4.4/1. Для этого письма постороннего исключаем до выбора даты. -/
theorem letter_exact (a : Input) (h : Admissible a) (b : Bool) :
    ((letter a.history (some b)).state (proposal a.history) a.cut).map stamp =
      .ok (boundary a.history b) := by
  by_cases other : a.history.sender = .other
  · rw [BookPointClaims.outsider]
    · simp [boundary,other,Except.map,stamp]
    · change a.history.sender.party ≠ seller
      rw [other]; decide
    · change a.history.sender.party ≠ buyer
      rw [other]; decide
  rw [h.cut]
  generalize a.history = j at *
  obtain ⟨_,_,_,_,_,_,sender,_,_,_,_,_,_⟩ := j
  cases sender <;> cases b <;> first | rfl | exact (other rfl).elim

def activeAmount (a : Input) (r : Reading) (limit : Option Moment) :=
  AssignedSetoff.eligible r (declaration a (principal (admission a).ledger))
    (duty a) (basis a).arisen a.cut limit

def perUnit (r : Reading) (k : Nat) :=
  match r with
  | .sarbash2016 => BookAssigned.strict k k k true
  | .inclusive322 => BookAssigned.amount .inclusive322 k k k true
  | .plenum54 => BookAssigned.amount .plenum54 k k k true

/-- 6.6/§. Переносим единичную проверку именно на это встречное требование.
Включающий вариант и позднейшая трактовка совпадают здесь из-за срока. -/
theorem unit_transport (a : Input) (h : Admissible a) (r : Reading) :
    activeAmount a r (some (day a.history.arisen)) =
      (perUnit r a.history.arisen).map (· * a.history.counter) := by
  have before : a.history.arisen ≤ 20 := by have := h.schedule; omega
  unfold activeAmount
  rw [h.cut]
  cases r <;> simp [AssignedSetoff.eligible,basis,duty,declaration,perUnit,
    BookAssigned.strict,BookAssigned.amount,BookOverdue.day,Defences.aroseAtBoundary,
    day,Moment.before,Nat.not_lt.mpr before,bind,Except.bind,pure,Except.pure,Except.map,Option.any,Defences.survives]

theorem coincident (a : Input) (h : Admissible a) (r : Reading) :
    activeAmount a r (some (day a.history.arisen)) =
      .ok (if r == .sarbash2016 then 0 else a.history.counter) := by
  have before : a.history.arisen ≤ 20 := by have := h.schedule; omega
  obtain ⟨inclusive,strict⟩ := BookAssigned.boundaryCase a.history.arisen before
  rw [unit_transport a h]
  cases r with
  | sarbash2016 => simp [perUnit,strict,Except.map]
  | inclusive322 => simp [perUnit,inclusive,Except.map]
  | plenum54 =>
    have same : perUnit .plenum54 a.history.arisen = .ok 1 := by
      simp [perUnit,BookAssigned.amount,AssignedSetoff.eligible,BookOverdue.day,
        Moment.before,Defences.survives,Option.any,pure,Except.pure,Nat.not_lt.mpr before,bind,Except.bind]
    simp [same,Except.map]

def inTime (j : Journal) (r : Reading) : Bool :=
  if r == .sarbash2016 then j.arisen < 10 else j.arisen ≤ 10

def eligibleUnits (j : Journal) (r : Reading) (b : Bool) : Nat :=
  if (boundary j b).isSome && !inTime j r then 0 else j.counter

theorem eligible_exact (a : Input) (h : Admissible a) (b : Bool) :
    activeAmount a a.reading (boundary a.history b) =
      .ok (eligibleUnits a.history a.reading b) := by
  have before : a.history.arisen ≤ 20 := by have := h.schedule; omega
  unfold eligibleUnits boundary
  split
  · by_cases eq : a.history.arisen = 10
    · have atEdge := coincident a h a.reading
      rw [eq] at atEdge
      rw [atEdge]
      simp [inTime,eq]
    unfold activeAmount
    rw [h.cut]
    cases a.reading <;>
      simp [AssignedSetoff.eligible,basis,duty,declaration,day,Moment.before,Nat.not_lt.mpr before,bind,Except.bind,
        pure,Except.pure,Option.any,Defences.survives,inTime] <;>
      split <;> first | rfl | (split <;> first | rfl | omega)
  · unfold activeAmount
    rw [h.cut]
    simp [AssignedSetoff.eligible,basis,duty,declaration,day,Moment.before,Nat.not_lt.mpr before,bind,Except.bind,
      pure,Except.pure,Option.any,Defences.survives]

def room (paid n g cap : Nat) : Nat :=
  Setoff.availableAmount (some cap) 0 [⟨0,n⟩] [⟨paid,paid+g⟩]

def Maximal (n g cap u : Nat) : Prop :=
  u ≤ n ∧ u ≤ g ∧ u ≤ cap ∧ (u = n ∨ u = g ∨ u = cap)

/-- 6.4/§. Координаты в исходном праве начинаются после уже внесённого платежа.
От тестовой проводки переносится лишь число единиц, не адрес и не дата. -/
theorem room_iff (paid n g cap u : Nat) : u = room paid n g cap ↔ Maximal n g cap u := by
  have e : room paid n g cap = (BookOffset.posting n g cap).units := by
    simp [room,Setoff.availableAmount,Setoff.portionUnits,Option.elim,BookOffset.posting]
    omega
  rw [e]
  exact BookOffset.maximal n g cap u

end Obligations.Audit.Cession
