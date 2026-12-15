import Audit.BookEarlySale
namespace Obligations.Audit.BookEarlySale
open Surety BookFill BookFill.ChargeTests BookSanctionTests Damages DefaultInterest
set_option maxRecDepth 8192
set_option maxHeartbeats 2400000
local notation "Q" => ctx policy
abbrev cutDay := (Q).interest.cut

def opening (e : Edit) (d : Nat) :=
  if d < 4 then (BookSanctions.account Q).incident.breachOn d
  else dueBase (position (before e (d-1)) (d-1)).due

def account (e : Edit) : Account String String :=
  let a := BookSanctions.account Q
  {a with incident := {a.incident with breachOn := opening e}}

def bill (e : Edit) (a : Accrued) : BookSanctions.Case String String :=
  {Q with interest := {(Q).interest with history :=
    {(Q).interest.history with account := account e, accrual := a}}}

def assess (e : Edit) := (account e).accrued cutDay cutDay

theorem bases (e : Edit) :
    opening e 2 = some 2000 ∧ opening e 3 = some 1000 ∧
    opening e 4 = dueBase (e.face - 1100) := by
  refine ⟨rfl,rfl,?_⟩
  have eq : (view e 3).debtor.principal = e.face := by
    simp [view,Change.reading,BookLife.change]
    all_goals split <;> rfl
  change dueBase (position (revised (view e 3).debtor.principal) 3).due = _
  rw [eq]
  change dueBase (min (e.face-1100) ((0+e.face)-1100)) = _
  simp

def verified (e : Edit) (a : Accrued) :=
  let q := bill e a
  assess e = .ok a ∧
  (BookSanctions.hearing q).checkTariff (BookSanctions.tariff q) (BookSanctions.file q) = .ok () ∧
  (account e).price (BookSanctions.file q) {} cutDay cutDay = .ok (BookSanctions.price q)

theorem valid (e : Edit) (a : Accrued) :
    BookSanctions.valid (bill e a) ↔ verified e a := by
  refine ⟨fun h => ⟨h.1.2.2.2.2.1,h.2.2.1,h.2.2.2.2.2.2.2.1⟩,fun h => ?_⟩
  exact ⟨⟨rfl,rfl,rfl,rfl,h.1,rfl,(by change (2000 : Nat) ≠ 0; decide),rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩,
    rfl,h.2.1,.inr ⟨16,rfl⟩,rfl,rfl,rfl,h.2.2,rfl⟩

theorem linked (e : Edit) (a : Accrued) :
    sameClaim limited (bill e a) (before e 2) := ⟨rfl,rfl,rfl,by change 2 < 4; decide,rfl⟩

end Obligations.Audit.BookEarlySale
