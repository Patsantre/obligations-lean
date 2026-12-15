import Audit.BookSalesRead
namespace Obligations.Audit.BookFill.Sales
open Consistency Composition BookReadings BookChronology Identity
open Surety
variable {Id P I : Type} [DecidableEq Id] [DecidableEq P] {r : Profile}

open Events

structure Batch (d : Identity.Case Id P sarbash) (rows : List (Notice Id)) where
  base : PostedPayments Id P
  lots : List Lot
  pool : Balances
  entryDay : Nat
  cutoff : Nat
  post : d.p.post = .ok base
  read : readLots rows (debtOf d.p) d.p.suretyPayment.day d.cut d.day = some lots
  start : accounts base d.p.suretyPayment.day = pool
  stable : ∀ x ∈ lots, accounts base x.sold.day = pool
  later : ∀ x ∈ lots, cutoff < x.sold.day
  summary : d.out = receive base entryDay (splitAll pool lots)
  final : (applyLots base pool lots).file.collectiblePrincipal d.day d.p.demand none d.p.imputation =
    .ok d.amount

variable {rows : List (Notice Id)} {d : Identity.Case Id P sarbash} (b : Batch d rows)
def actual := applyLots b.base b.pool b.lots

def build : Identity.Case Id P sarbash := by
  have eq := unchanged b.base b.pool b.lots
  refine detail d (actual b) d.amount ?_ ?_ ?_ b.final
  · rw [b.summary]; exact eq.1
  · rw [b.summary]; exact eq.2.1
  rw [b.summary]
  exact congrArg (·.id) eq.2.2.1

theorem at_each (x : Lot) (mem : x ∈ b.lots) :
    accounts (build b).out x.sold.day =
      (allocate b.pool (total (through x.sold.day b.lots))).remaining := by
  have ord := (read_sound _ _ _ _ _ _ b.read).1
  rw [← split_exact]
  exact balances_at b.base b.pool b.lots x.sold.day ord (b.stable x mem)

theorem through_all (xs : List Lot) (t : Nat) (ok : ∀ x ∈ xs, x.sold.day ≤ t) : through t xs = xs := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    have tail := ih (fun y mem => ok y (List.mem_cons_of_mem _ mem))
    unfold through at *
    simp [ok x (.head _),tail]

theorem at_end (stable : accounts b.base d.day = b.pool) :
    accounts (build b).out d.day = (splitAll b.pool b.lots).remaining := by
  obtain ⟨ord,all⟩ := read_sound _ _ _ _ _ _ b.read
  have eq : through d.day b.lots = b.lots := by
    apply through_all
    intro x h
    obtain ⟨_,_,_,_,l,u,_⟩ := all x h
    exact Nat.le_trans l u
  exact (balances_at _ _ _ _ ord stable).trans (congrArg (fun xs => (splitAll b.pool xs).remaining) eq)

theorem no_early_credit (t : Nat) (h : t ≤ b.cutoff) :
    accounts (build b).out t = accounts b.base t :=
  before_all _ _ _ _ (fun x mem => Nat.lt_of_le_of_lt h (b.later x mem))

end Obligations.Audit.BookFill.Sales
