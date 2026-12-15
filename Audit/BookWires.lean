import Audit.BookLossReview
import Audit.WireBook

namespace Obligations.Audit.BookWires
open Consistency Composition PaymentAllocation PaymentComponents DesignatedPayment WireConsistency
open BookPayments BookReadings WireBook
open Surety (Moment)
variable {K P I B L : Type} {s : Sales K P I} [DecidableEq K] [DecidableEq B]
  (w : Book s B L)

def reading (r : Profile) : Reading := if r.wire54 then .plenum54 else .sarbash

theorem selected (r : Profile) (t : BookReadings.Terms) :
    choose r t (axis ⟨.performance,9⟩) = reading r := rfl

structure Row where
  day : Nat
  side : Side
  amount : Nat

def collect (cut : Nat) : List (Entry K B L) → List Row
  | [] => []
  | x :: xs =>
    let tail := collect cut xs
    match legalDay x.wire w.reading with
    | some (some day) => if day ≤ cut then ⟨day,x.side,x.amount⟩ :: tail else tail
    | _ => tail

def gross (day : Nat) (i : Side) : List Row → Nat
  | [] => 0
  | x :: xs => (if x.side = i ∧ x.day ≤ day then x.amount else 0) + gross day i xs

theorem gross_eq (cut day : Nat) (i : Side) (xs : List (Entry K B L)) :
    gross day i (collect w cut xs) = paid w (min day cut) i xs := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    cases e : legalDay x.wire w.reading with
    | none => simp [collect,paid,contribution,e,ih]
    | some date =>
      cases date with
      | none => simp [collect,paid,contribution,e,ih]
      | some stamp =>
        by_cases le : stamp ≤ cut <;> by_cases k : x.side = i <;>
          simp [collect,paid,contribution,e,le,k,ih,gross,Nat.le_min]

abbrev Debts := Side → Debt

def principal (a : Debts) : Amounts := ⟨(a .first).principal,(a .second).principal⟩

def update (a : Debts) (x : Row) (i : Side) : Debt :=
  if x.side = i then ((a i).settle x.amount (w.opening.charges i).priority).remaining else a i

def paymentPart (a : Debts) (x : Row) :=
  (a x.side).principal - (update w a x x.side).principal

def transfer (a : Debts) (x : Row) : Transfer :=
  ⟨⟨x.day,0⟩,paymentPart w a x,.atPayment x.side⟩

def project (a : Debts) : List Row → List Transfer
  | [] => []
  | x::xs => transfer w a x :: project (update w a x) xs

def events (h : Horizon) := project w w.opening.debt (collect w h.cut.day w.rows)

def key (i : Side) : Discharge.Target K P := ⟨(s.contract i).id,w.duty i,s.buyer,s.seller⟩

theorem different : BookPayments.distinct (key w) := by
  refine ⟨fun e => s.distinct (congrArg Discharge.Target.contract e),rfl,rfl⟩

theorem bound (a : Debts) (x : Row) :
    (update w a x x.side).principal ≤ (a x.side).principal := by
  simp only [update,if_true]
  exact remainingPrincipalBound ..

theorem part (a : Debts) (x : Row) (i : Side) :
    (a i).principal = (update w a x i).principal +
      (if x.side = i then paymentPart w a x else 0) := by
  by_cases e : x.side = i
  · subst i
    simp only [paymentPart,if_true]
    have := bound w a x
    omega
  · simp [update,e]

end Obligations.Audit.BookWires
