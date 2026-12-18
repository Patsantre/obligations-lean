import Audit.CessionJoint
import Audit.SetoffPostingConsistency

/-! Независимая сверка с полным вычислением из цепочки уступок.
Остатки читаются ещё раз из книги по адресам обязанностей.
Проверяется вся запись о зачёте, а не только число погашенных единиц. -/
namespace Obligations.Audit.Cession
open AssignedSetoff (Reading)
set_option maxRecDepth 8192
set_option maxHeartbeats 4000000

abbrev Raw := ClaimTransfer.Admission.Review Nat × AssignedSetoff.Result Nat

structure Trace where
  conditions : ClaimTransfer.Admission.Review Nat
  sums : Totals
  seller : Nat
  holder : Nat
  deal : String
  active : Discharge.Target String Nat
  passive : Discharge.Target String Nat
  rows : List Setoff.Match
  legs : Nat
  passiveLeft : Option Nat
  activeLeft : Option Nat
  grantLeft : Option Nat
  deriving DecidableEq

def traceOf (a : Input) (p : Raw) : Trace :=
  let r := p.2
  let x := r.notice.active.target
  let y := r.notice.passive.target
  let l := r.ledger
  let z := totals a p
  let part : Subsidiary.Portion := ⟨a.history.paid,a.history.paid+z.transferred⟩
  ⟨p.1,z,r.originalCreditor,r.holder,r.originalDeal,x,y,l.entries,l.book.records.length,
    (l.remaining y a.cut).toOption,(l.remaining x a.cut).toOption,
    if z.transferred = 0 then none else (l.remaining y a.cut (.part part)).toOption⟩

def postings (a : Input) (u : Nat) : List Setoff.Match :=
  if u = 0 then [] else
  [⟨offsetId,day (max 4 a.history.arisen),a.cut,0,a.history.paid,u,(contract,right)⟩]

def expect (a : Input) (z : Totals) : Trace :=
  ⟨reviewResult a.history,z,seller,if z.transferred = 0 then seller else buyer,
    sale,(basis a).counter,⟨contract,right,debtor,seller⟩,
    postings a z.applied,if z.applied = 0 then 0 else 2,
    some (z.old + z.new),some z.active,if z.transferred = 0 then none else some z.new⟩

def replay (a : Input) := (run a).map (traceOf a)

def expected (a : Input) : Except Failure Trace :=
  if (result a false).applied = (result a true).applied then .ok (expect a (result a false))
  else .error (.setoff (.notice .delivery))

/-- Закрытая версия факта вручения, с сохранением границы доступных сведений.
Наблюдаемое свидетельство не заменяется произвольным. -/
def complete (a : Input) (w : Bool) : Input :=
  {a with history := {a.history with receipt := some (received a w),learned := day 10}}

theorem completed_visible (a : Input) (h : Admissible a) (w : Bool) :
    visible (complete a w) = some (received a w) := by
  have t := h.seen
  rw [h.cut] at t
  have e : a.knownThrough.before (day 10) = false := by
    simp [Surety.Moment.before,day] at t ⊢
    omega
  simp [visible,complete,e]

theorem completed_result (a : Input) (h : Admissible a) (w t : Bool) :
    result (complete a w) t = result a w := by
  simp only [result,limits,received,completed_visible a h]
  rfl

theorem completed_expected (a : Input) (h : Admissible a) (w : Bool) :
    expected (complete a w) = .ok (expect a (result a w)) := by
  unfold expected
  rw [completed_result a h w false,completed_result a h w true,if_pos rfl]
  rfl

theorem unique_post (a : Input) (u : Nat) (side : Bool) (i : Nat) :
    Setoff.Match.unitCount (postings a u) side i ≤ 1 := by
  by_cases zero : u = 0
  · simp [Setoff.Match.unitCount,postings,zero]
  simp [Setoff.Match.unitCount,postings,zero,List.filter]
  split <;> simp

theorem assigned_only (a : Input) (h : Admissible a) (w : Bool) (m : Setoff.Match)
    (mem : m ∈ postings a (result a w).applied) (i : Nat)
    (inside : m.passivePart.has i = true) :
    a.history.paid ≤ i ∧ i < a.history.paid+(result a w).transferred ∧
    i < a.history.face := by
  obtain ⟨_,title,⟨_,within,_,_⟩,_,_,_⟩ := realizes a h w
  unfold postings at mem
  split at mem
  · contradiction
  simp at mem
  subst m
  simp [Setoff.Match.passivePart,Subsidiary.Portion.has] at inside
  omega

end Obligations.Audit.Cession
