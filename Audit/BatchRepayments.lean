import Audit.BatchTitleBook

namespace Obligations.Audit.BatchRepayments
open Consistency Composition BatchTimeline BatchPayments BatchSettlement BatchMixedPayments
open BatchTitleBook BatchIdentityFields
open BatchWires (unique occurrences)
open Surety (Moment)
open WireConsistency (Reading)

structure Payment (P : Type) where
  receipt : String
  debtor : P
  recipient : P
  day : Nat
  amount : Nat

variable {I P Q R : Type} [DecidableEq P]
variable (plan : String → Line P Q R) (docs : List String) (through : Nat)
  (source : String → Payment P)

/-- Уже полученные суммы после закрытия дня перехода. Коллизии номеров
с исходными платежами исключены. Непривязанные записи видны отдельно. -/
def eligible (i : String) : Bool :=
  let p := source i
  !(docs.contains i) && decide (p.receipt ∈ docs) && decide (p.day ≤ through) &&
    match plan p.receipt with
    | .wire _ _ => false
    | .cash c => decide (c.history.day < p.day) && p.debtor == c.sales.buyer &&
      p.recipient == c.history.payment.payer

def collect (k : String) : List String → List Nat
  | [] => []
  | i :: is =>
    let tail := collect k is
    if eligible plan docs through source i && (source i).receipt == k
      then (source i).amount :: tail else tail

def follow (ids : List String) (k : String) :=
  collect plan docs through source k (unique ids)

def unlinked (i : String) :=
  if eligible plan docs through source i then 0 else (source i).amount

def amounts (xs : List String) (k : String) :=
  match plan k with
  | .wire _ _ => 0
  | .cash _ => sum id (collect plan docs through source k xs)

theorem index (xs ks : List String) (i : String) :
    sum (amounts plan docs through source (i::xs)) ks =
      sum (amounts plan docs through source xs) ks +
      occurrences (source i).receipt ks *
        (if eligible plan docs through source i then (source i).amount else 0) := by
  induction ks with
  | nil => simp [sum,occurrences]
  | cons k ks ih =>
    rw [sum,sum,ih]
    by_cases same : k = (source i).receipt
    · subst k
      simp only [occurrences,List.filter,beq_self_eq_true,List.length_cons,Nat.succ_mul]
      cases line : plan (source i).receipt with
      | wire t d =>
        have no : eligible plan docs through source i = false := by simp [eligible,line]
        simp [amounts,line,no]
      | cash c =>
        simp only [amounts,line,collect,beq_self_eq_true,Bool.and_true]
        cases eligible plan docs through source i <;> simp [sum,Nat.add_assoc,Nat.add_left_comm,Nat.add_comm]
    · have diff := (beq_eq_false_iff_ne _ _).mpr same
      have rev := (beq_eq_false_iff_ne _ _).mpr (Ne.symm same)
      simp [occurrences,List.filter,diff,amounts,collect,rev,Nat.add_assoc]

theorem distribute (xs : List String) :
    sum (amounts plan docs through source xs) (unique docs) +
      sum (unlinked plan docs through source) xs = sum (fun i => (source i).amount) xs := by
  induction xs with
  | nil =>
    generalize unique docs = ks
    induction ks with
    | nil => rfl
    | cons k ks ih =>
      have zero : amounts plan docs through source [] k = 0 := by
        unfold amounts; cases plan k <;> rfl
      simp only [sum,zero,Nat.zero_add] at *; exact ih
  | cons i xs ih =>
    rw [index,BatchWires.once]
    simp only [sum,← ih]
    unfold unlinked
    cases e : eligible plan docs through source i with
    | false => simp [Nat.add_left_comm]
    | true =>
      have mem : (source i).receipt ∈ docs := by
        have h := e
        simp only [eligible,Bool.and_eq_true] at h
        simpa using h.1.1.2
      simp [mem]
      omega

theorem posted (ids ks : List String) (rs : List Answer) (ns : Notices P) (b : Ledger P)
    (ok : path ns b (events plan ks) rs) :
    sum Row.later (book (follow plan docs through source ids) plan ks rs) =
      sum (amounts plan docs through source (unique ids)) ks := by
  induction ks generalizing b rs with
  | nil => cases rs <;> rfl
  | cons k ks ih =>
    cases rs with
    | nil => contradiction
    | cons r rs =>
      change accepted ns b (toEvent (plan k)) r ∧
        path ns (write b (toEvent (plan k)) r) (events plan ks) rs at ok
      change (row (follow plan docs through source ids) k r (plan k)).later +
        sum Row.later (book (follow plan docs through source ids) plan ks rs) = _
      rw [ih _ _ ok.2,sum]
      unfold amounts
      cases plan k <;> rfl


variable (ids : List String) (src : BatchTiming.Source P) (cut : Moment) (reading : Reading)
  (s : Archive P) (req : I → Request P) (a : Assessment (BatchParagraphs.Input P) Unit)

def complete (rs : List Answer) (x : Base I P) :=
  let payments := follow plan docs through source ids
  let zs := book payments plan (unique docs) rs
  reconciled payments plan docs a rs x ∧
  sum Row.repaid zs + sum Row.excess zs + sum (unlinked plan docs through source) (unique ids) =
    sum (fun i => (source i).amount) (unique ids)

theorem agree (rs : List Answer) (x : Base I P)
    (w : Witness (BatchMixedPayments.model src cut reading plan s req docs) a (rs,x)) :
    complete plan docs through source ids a rs x := by
  have proof := BatchTitleBook.agree (follow plan docs through source ids)
    plan src cut reading s req docs a rs x w
  refine ⟨proof,?_⟩
  rw [proof.2.2.2.1,posted plan docs through source ids _ _ _ _ w.1.1.2.1]
  exact distribute ..

theorem realizable (h : (BatchMixedPayments.model src cut reading plan s req docs).admissible a) :
    ∃ ys y, Witness (BatchMixedPayments.model src cut reading plan s req docs) a (ys,y) ∧
      ∀ day payments keys, complete plan docs day payments keys a ys y := by
  obtain ⟨⟨ys,y⟩,w⟩ := BatchMixedPayments.realizable src cut reading plan s req docs a h
  exact ⟨ys,y,w,fun day payments keys =>
    agree plan docs day payments keys src cut reading s req a ys y w⟩

theorem repeated (xs ys : List String) (i : String) (prior : i ∈ xs)
    (rs : List Answer) (x : Base I P) :
    complete plan docs through source (xs ++ i :: ys) a rs x ↔
    complete plan docs through source (xs ++ ys) a rs x := by
  unfold complete follow
  rw [BatchStatement.repeat_id xs ys i prior]

end Obligations.Audit.BatchRepayments
