import Audit.ChoiceLossBook
import Audit.SettlementSecurity

namespace Obligations.Audit.SettlementDocuments
open Consistency Composition SettlementBook SettlementSecurity SettlementSeries
open PaymentSuretyBook (History)
variable {I K P : Type}

/-- Внешняя нумерация ранее проведённых документов в порядке видимых
строк каждого источника. Начальные платежи по двум займам, дополнительные
проводки и журнал распределения учитываются раздельно. -/
structure Numbers where
  first : List Nat
  second : List Nat
  earlier : List Nat
  allocated : List Nat

def pair (ids values : List Nat) : List Receipt :=
  (ids.zip values).map fun x => ⟨x.1,x.2⟩

variable (a : Assessment (History K P) Unit) (ns : Numbers) (ps : List (Entry I))

def visible (day cash : α → Nat) (xs : List α) :=
  (xs.filter fun x => decide (day x ≤ a.cut.day)).map cash

def first := visible a (fun x => x.day) (fun x => x.amount) a.history.file.loan.payments
def second := visible a (fun x => x.day) (fun x => x.amount) a.history.other.payments
def earlier := visible a Surety.Receipt.day Surety.Receipt.amount a.history.file.journal
def allocated := visible a PaymentSuretyReplay.Payment.day PaymentSuretyReplay.Payment.cash a.history.payments

def prior := pair ns.first (first a) ++ pair ns.second (second a) ++
  pair ns.earlier (earlier a) ++ pair ns.allocated (allocated a)

def distinct : List Receipt → Bool
  | [] => true
  | p :: rest => !(rest.any fun q => q.id == p.id) && distinct rest

def Separate : List Receipt → Prop
  | [] => True
  | p :: rest => (∀ q ∈ rest, q.id ≠ p.id) ∧ Separate rest

def Complete :=
  ns.first.length = (first a).length ∧ ns.second.length = (second a).length ∧
  ns.earlier.length = (earlier a).length ∧ ns.allocated.length = (allocated a).length

def Fresh :=
  Complete a ns ∧ Separate (prior a ns) ∧
  ∀ p ∈ prior a ns, ∀ q ∈ ps, q.receipt.id ≠ p.id

instance : Decidable (Complete a ns) := by unfold Complete; infer_instance

def check := decide (Complete a ns) && distinct (prior a ns) &&
  (prior a ns).all fun p => ps.all fun q => decide (q.receipt.id ≠ p.id)

theorem separate_iff (xs : List Receipt) : distinct xs = true ↔ Separate xs := by
  induction xs with
  | nil => simp [distinct,Separate]
  | cons p xs ih =>
    simp [distinct,Separate,ih]
    intro _
    rw [← Bool.not_eq_true]
    simp [List.any_eq_true]

theorem check_iff : check a ns ps = true ↔ Fresh a ns ps := by
  simp only [check,Fresh,Bool.and_eq_true,decide_eq_true_eq,separate_iff,List.all_eq_true,and_assoc]

def sumCash : List Nat → Nat
  | [] => 0
  | x :: xs => x + sumCash xs

theorem pair_cash (ids values : List Nat) (h : ids.length = values.length) :
    (pair ids values).map Receipt.cash = values := by
  induction ids generalizing values with
  | nil => cases values <;> simp_all [pair]
  | cons i ids ih =>
    cases values with
    | nil => contradiction
    | cons v vs =>
      have e := ih vs (Nat.succ.inj h)
      change v :: (pair ids vs).map Receipt.cash = v :: vs
      rw [e]

theorem counted (xs ys : List Receipt) (sep : Separate xs)
    (fresh : ∀ p ∈ xs, ∀ q ∈ ys, q.id ≠ p.id) :
    total (xs ++ ys) = sumCash (xs.map Receipt.cash) + total ys := by
  induction xs with
  | nil => simp [sumCash]
  | cons p xs ih =>
    rw [Separate] at sep
    have unseen : ((xs ++ ys).any fun q => q.id == p.id) ≠ true := by
      intro seen
      obtain ⟨q,h,e⟩ := List.any_eq_true.mp seen
      rcases (ChoiceLossBook.mem_append ..).mp h with l|r
      · exact sep.1 q l (by simpa using e)
      · exact fresh p (.head _) q r (by simpa using e)
    rw [List.cons_append,total,if_neg unseen,ih sep.2 (fun p h => fresh p (.tail _ h))]
    simp only [List.map_cons,sumCash]
    omega

theorem conservation (ok : Fresh a ns ps) :
    total (prior a ns ++ ps.map Entry.receipt) =
      sumCash (first a ++ second a ++ earlier a ++ allocated a) + bank ps := by
  rw [counted _ _ ok.2.1 (by
    intro p hp r hr
    obtain ⟨q,hq,rfl⟩ := List.mem_map.mp hr
    exact ok.2.2 p hp q hq)]
  obtain ⟨f,s,e,c⟩ := ok.1
  simp only [prior,List.map_append,pair_cash _ _ f,pair_cash _ _ s,pair_cash _ _ e,
    pair_cash _ _ c,bank]

variable [DecidableEq I] [DecidableEq K] [DecidableEq P]
  (rs : I → SettlementReview.Record) (is : List I) (n : I → Option Nat) (i : I)

def checked := check a ns ps && checkSelected rs is ps n i a

theorem checked_iff (roster : Roster is) :
    checked a ns ps rs is n i = true ↔ Fresh a ns ps ∧
      ∃ bounds, (linked rs is ps n i bounds K P).admissible a ∧
        ∃ o, Witness (linked rs is ps n i bounds K P) a o := by
  rw [checked,Bool.and_eq_true,check_iff,selected_iff _ _ _ _ _ _ roster]

end Obligations.Audit.SettlementDocuments
