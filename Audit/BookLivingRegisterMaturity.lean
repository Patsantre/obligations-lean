import Audit.BookLivingRegisterShift
namespace Obligations.Audit.BookLivingRegister
open MaintenancePayments MaintenanceConsistency PaymentAllocation Consistency Composition
set_option maxRecDepth 8192
set_option maxHeartbeats 4500000

def alike (a : Award Nat) (i j : Nat) :=
  ∀ s, i < (a.period s).dueDay ↔ j < (a.period s).dueDay

theorem balances (a : Award Nat) (l : Ledger) (i j n : Nat) (u : Direction Side)
    (h : alike a i j) : a.book l i n u = a.book l j n u := by
  have f : i < a.first.dueDay ↔ j < a.first.dueDay := h .first
  have s : i < a.second.dueDay ↔ j < a.second.dueDay := h .second
  have order : datedOrder a.first.dueDay a.second.dueDay .unsecured .unsecured i u =
      datedOrder a.first.dueDay a.second.dueDay .unsecured .unsecured j u := by
    cases u <;> simp only [datedOrder,PairTiming.defaultOrder,f,s,
      show a.first.dueDay ≤ i ↔ a.first.dueDay ≤ j by omega,
      show a.second.dueDay ≤ i ↔ a.second.dueDay ≤ j by omega]
  have rem (p : Side) : a.remaining l p i = a.remaining l p j := by
    simp only [Award.remaining,h p]
  simp only [Award.book,order,rem,h .first,h .second]

def ordered (x : Case) (m : Mode) (d i : Nat) :=
  ∀ t, x.2.previous.foldlM ((plan x.2.award m).postTransfer d) (0,Ledger.mk ⟨0,0⟩ 0) =
    .ok t → t.1 ≤ i

theorem merged (x : Case) (m : Mode) (i j d : Nat) (left : i ≤ d) (right : j ≤ d)
    (p : ordered x m d i) (q : ordered x m d j) (h : alike (plan x.2.award m) i j) :
    observed (file x m (some i)) d = observed (file x m (some j)) d := by
  rw [sameBook]
  unfold book file Award.ledgerThrough
  dsimp only
  rw [pass,pass]
  cases k : x.2.previous.foldlM ((plan x.2.award m).postTransfer d) (0,Ledger.mk ⟨0,0⟩ 0) with
  | error e => rfl
  | ok t =>
    rcases t with ⟨r,l⟩
    have pi : r ≤ i := p _ k
    have pj : r ≤ j := q _ k
    simp only [Except.bind,bind,Award.postTransfer,transfer,BankPayment.Wire.performanceDay,
      show (0:Nat) ≠ 1 by decide,if_neg,Nat.not_lt_of_ge left,Nat.not_lt_of_ge right,
      Nat.not_lt_of_ge pi,Nat.not_lt_of_ge pj,balances _ l i j _ _ h]
    cases (plan x.2.award m).book l j (paid x) x.2.designation <;> rfl

end Obligations.Audit.BookLivingRegister
