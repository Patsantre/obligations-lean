import Audit.BookQueuePeriodsCap
namespace Obligations.Audit.BookQueuePeriods
open BookLivingRegister PaymentComponents PaymentAllocation MaintenanceConsistency MaintenancePayments
set_option maxRecDepth 8192
set_option maxHeartbeats 4000000
open BookImpute (choose binary)

def notice (u : Direction Side) : BookImpute.Notice :=
  match u with
  | .absent | .late => .absent
  | .atPayment s => .sent .conduct s (some true) .during
  | .promptlyAfter s => .sent .conduct s (some true) .prompt

def request (a : Award Nat) (u : Direction Side) :=
  {binary a.first.dueDay a.second.dueDay false false with notice := notice u}

def order : Direction Side → Order
  | .absent | .late => .firstThen .first
  | .atPayment s | .promptlyAfter s => .only s

theorem defaultOrder (a : Award Nat) :
    choose (binary a.first.dueDay a.second.dueDay false false) = .ok (.firstThen .first) := by
  rw [BookImpute.equal_security (binary a.first.dueDay a.second.dueDay false false) rfl rfl false rfl rfl]
  simp [binary,BookImpute.chronological,BookImpute.dates,a.successive]

theorem orderExact (a : Award Nat) (d : Nat) (u : Direction Side) :
    choose (request a u) = .ok (order u) ∧
    datedOrder a.first.dueDay a.second.dueDay .unsecured .unsecured d u = order u := by
  have yes := defaultOrder a
  have both : choose (binary a.first.dueDay a.second.dueDay false false) =
      .ok ((PairTiming.dated a.first.dueDay a.second.dueDay).defaultOrder .unsecured .unsecured d) := by
    apply Classical.byContradiction
    intro h
    have := (BookImpute.divergence a.first.dueDay a.second.dueDay d false false).mp h
    simp at this
  have first := Except.ok.inj (both.symm.trans yes)
  cases u with
  | absent | late => exact ⟨yes,first⟩
  | atPayment s => exact ⟨BookImpute.priority (request a (.atPayment s)) s .conduct .during (Or.inr (Or.inl rfl)),rfl⟩
  | promptlyAfter s => exact ⟨BookImpute.priority (request a (.promptlyAfter s)) s .conduct .prompt (Or.inr (Or.inr rfl)),rfl⟩

theorem between (a : Award Nat) (d : Nat) (mature : a.first.dueDay ≤ d)
    (next : d < a.second.dueDay) :
    choose (binary a.first.dueDay a.second.dueDay true false) = .ok (.firstThen .second) ∧
    (PairTiming.dated a.first.dueDay a.second.dueDay).defaultOrder .securedOtherwise .unsecured d =
      .firstThen .first ∧
    choose (binary a.first.dueDay a.second.dueDay false true) = .ok (.firstThen .first) := by
  refine ⟨?_,?_,BookImpute.unsecured _ rfl rfl rfl rfl⟩
  · rfl
  simp [PairTiming.defaultOrder,mature,next,Id.run]

end Obligations.Audit.BookQueuePeriods
