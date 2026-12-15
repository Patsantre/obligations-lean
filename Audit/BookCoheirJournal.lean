import Audit.BookCoheirPayments
namespace Obligations.Audit.BookCoheir
set_option maxRecDepth 8192
set_option maxHeartbeats 2000000
set_option synthInstance.maxSize 512
open BookApportion BookCoincide
open StatutoryDebt (Holder HeirFact)
open ClaimTransfer.Statutory (Evidence)
open Surety (Moment)


abbrev Row := ClaimTransfer.Entry String (DebtAssumption.Posting String String String)

def posting (b : Budget) (currency : String) (others : List Expense) (r : Row) :=
  match r.event with
  | .external x =>
    decide (x.payer ∈ b.others ∧ x.recipient = b.creditor ∧ x.item = currency ∧ x.capacity = DebtAssumption.Capacity.principal) &&
    others.all (fun e => decide (e.id ≠ r.id))
  | _ => false

def paid : List Row → Amounts
  | [] => fun _ => 0
  | r::rs => match r.event with
    | .external x => add (single x.payer x.units) (paid rs)
    | _ => paid rs

def units : List Row → Nat
  | [] => 0
  | r::rs => match r.event with
    | .external x => x.units + units rs
    | _ => units rs

theorem booked (b : Budget) (h : b.valid) (currency : String) (costs : List Expense)
    (rows : List Row) (ok : ∀ r ∈ rows, posting b currency costs r = true) :
    sum (paid rows) b.others = units rows ∧ ∀ i, i ∉ b.others → paid rows i = 0 := by
  induction rows with
  | nil =>
    have empty (ks) : sum (fun _ => 0) ks = 0 := by induction ks <;> simp_all [sum]
    exact ⟨empty _,fun _ _ => rfl⟩
  | cons r rs ih =>
    obtain ⟨eq,off⟩ := ih (fun x m => ok _ (.tail _ m))
    have v := ok r (.head _)
    cases e : r.event <;> simp only [posting,e,Bool.and_eq_true,decide_eq_true_eq] at v <;>
      try contradiction
    rename_i x
    have m := v.1.1
    simp only [paid,units,e,sum_add,single_sum _ h.1,if_pos m,eq,true_and]
    intro i no
    have ne : i ≠ x.payer := by rintro rfl; contradiction
    simp [add,single,ne,off i no]

structure Ledger where
  b : Budget
  rows : List Row

namespace File
variable (f : File)

def openingFile : File := {f with estate := {f.estate with journal := []}}
def timely := !(f.estate.journal.any fun r => r.right == f.bond.key.duty && !f.event.when.before r.time)
def receipts := ClaimTransfer.rowsThrough f.bond.key.duty f.event.when f.cut f.estate.journal

def scan (currency : String) : Except Failure Ledger := do
  let b ← f.openingFile.read
  let costs ← f.expenses.mapError Failure.expenses
  let rows ← f.receipts.mapError Failure.expenses
  if !f.timely || !(rows.all (posting b currency costs)) then throw .journal
  if !(b.others.all fun i => decide (paid rows i ≤ b.room i)) || units rows > b.debt then throw .overdrawn
  return ⟨b,rows⟩

theorem scan_exact (currency : String) (l : Ledger) : f.scan currency = .ok l ↔
    f.openingFile.read = .ok l.b ∧ f.receipts = .ok l.rows ∧ f.timely = true ∧
    (∃ costs, f.expenses = .ok costs ∧ ∀ r ∈ l.rows, posting l.b currency costs r = true) ∧
    (∀ i ∈ l.b.others, paid l.rows i ≤ l.b.room i) ∧ units l.rows ≤ l.b.debt := by
  cases l with
  | mk b rs =>
    cases a : f.openingFile.read <;> cases c : f.expenses <;> cases e : f.receipts <;>
      simp [scan,a,c,e,Except.mapError,bind,Except.bind,pure,Except.pure,throw,MonadExceptOf.throw]
    split <;> try split
    all_goals simp [List.all_eq_true] at *
    · rename_i bad
      rintro rfl rfl time each _
      exact False.elim (bad.elim (fun h => Bool.noConfusion (h.symm.trans time))
        (fun h => Bool.noConfusion (h.symm.trans (List.all_eq_true.mpr each))))
    · rename_i bad _
      rintro rfl rfl _ _ each
      exact bad.resolve_left (fun h => Bool.noConfusion (h.symm.trans
        (List.all_eq_true.mpr (fun i m => decide_eq_true (each i m)))))
    rintro rfl rfl
    simp_all

end File

end Obligations.Audit.BookCoheir
