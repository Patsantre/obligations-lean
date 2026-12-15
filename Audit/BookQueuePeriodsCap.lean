import Audit.BookQueuePeriodsRoom
namespace Obligations.Audit.BookQueuePeriods
open BookLivingRegister PaymentComponents PaymentAllocation MaintenanceConsistency MaintenancePayments
set_option maxRecDepth 8192
set_option maxHeartbeats 4000000

def bounded (a : Award Nat) (cut : Nat) (l : Ledger) :=
  ∀ s, credit l s ≤ capacity a s cut

theorem step (a : Award Nat) (cut : Nat) (l z : Ledger) (d n : Nat) (u : Direction Side)
    (ok : a.book l d n u = .ok z) (seen : d ≤ cut) (h : bounded a cut l) :
    bounded a cut z := by
  let o := datedOrder a.first.dueDay a.second.dueDay .unsecured .unsecured d u
  let run : Except Issue Ledger := do
    let b : Amounts := ⟨← room a l d o .first, ← room a l d o .second⟩
    let entry ← (o.credit b n).mapError Issue.allocation
    return ⟨⟨l.credited.first + entry.shares.first,l.credited.second + entry.shares.second⟩,
      l.unapplied + entry.unapplied⟩
  change run = .ok z at ok
  dsimp only [run] at ok
  cases f : room a l d o .first with
  | error e => simp [f,bind,Except.bind] at ok
  | ok x =>
    cases g : room a l d o .second with
    | error e => simp [f,g,bind,Except.bind] at ok
    | ok y =>
      cases k : o.credit ⟨x,y⟩ n with
      | error e => simp [f,g,k,bind,Except.bind,Except.mapError] at ok
      | ok v =>
        simp [f,g,k,bind,Except.bind,Except.mapError,pure,Except.pure] at ok
        subst z
        have aux (s : Side) (i j : Nat) (r : room a l d o s = .ok i) (le : j ≤ i) :
            credit l s + j ≤ capacity a s cut := by
          have := increasing a s d cut seen
          have b := fits a s l d o i r
          have c := h s
          omega
        intro s
        cases s
        · exact aux .first x v.shares.first f v.withinFirst
        exact aux .second y v.shares.second g v.withinSecond

theorem post (a : Award Nat) (cut : Nat) (x y : Nat × Ledger) (t : Wire)
    (posted : a.postTransfer cut x t = .ok y) (h : bounded a cut x.2) :
    bounded a cut y.2 := by
  obtain ⟨last,l⟩ := x
  cases hd : t.wire.performanceDay with
  | none =>
    simp [Award.postTransfer,hd,pure,Except.pure] at posted
    cases posted
    exact h
  | some day =>
    by_cases future : cut < day
    · simp [Award.postTransfer,hd,future,pure,Except.pure] at posted
      cases posted
      exact h
    cases k : a.book l day t.amount t.designation <;> by_cases late : day < last <;>
      simp [Award.postTransfer,hd,k,future,late,bind,Except.bind,pure,Except.pure] at posted
    cases posted
    exact step _ _ _ _ _ _ _ k (Nat.le_of_not_lt future) h

theorem journal (a : Award Nat) (cut : Nat) (ts : List Wire) (l : Ledger)
    (posted : a.ledgerThrough ts cut = .ok l) : bounded a cut l := by
  have run (items : List Wire) (x y : Nat × Ledger)
      (k : items.foldlM (a.postTransfer cut) x = .ok y) (h : bounded a cut x.2) :
      bounded a cut y.2 := by
    induction items generalizing x with
    | nil => cases k; exact h
    | cons t items ih =>
      cases e : a.postTransfer cut x t with
      | error err => simp [List.foldlM,e,bind,Except.bind] at k
      | ok z =>
        simp [List.foldlM,e,bind,Except.bind] at k
        exact ih z k (post a cut x z t e h)
  unfold Award.ledgerThrough at posted
  cases e : ts.foldlM (a.postTransfer cut) (0, Ledger.mk ⟨0,0⟩ 0) with
  | error err => simp [e,bind,Except.bind] at posted
  | ok z =>
    simp [e,bind,Except.bind,pure,Except.pure] at posted
    subst l
    exact run ts _ z e (by intro s;cases s <;> exact Nat.zero_le _)

end Obligations.Audit.BookQueuePeriods
