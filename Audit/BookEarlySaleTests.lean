import Audit.BookEarlySaleDecision
namespace Obligations.Audit.BookEarlySale
open Surety BookFill BookFill.ChargeTests BookSanctionTests Damages DefaultInterest BookReadings
set_option maxRecDepth 8192
set_option maxHeartbeats 1200000

structure Replay (e : Edit) (cash : Nat) (a : Accrued) (x : BookSanctions.Result)
    (s : Distribution) : Prop where
  prior : limited.post = .ok (ledger e cash 2)
  common : sameClaim limited (bill e a) (ledger e cash 2)
  interest : accepted e a x
  sale : (accounts (before e 5) 5).distribute cash (choose sarbash ⟨none,.prohibited⟩ .priority) = .ok s
  final : (ledger e cash 5).file.balances 5 = .ok s.remaining

theorem replay (e : Edit) (cash : Nat) (a : Accrued) (s : Distribution) :
    (∃ x, Replay e cash a x s) ↔ verified e a ∧ s = allocation e cash := by
  constructor
  · rintro ⟨x,h⟩
    exact ⟨(exists_iff e a).mp ⟨x,h.interest⟩,
      Except.ok.inj (h.sale.symm.trans (split e cash ⟨none,.prohibited⟩))⟩
  rintro ⟨ok,rfl⟩
  obtain ⟨x,h⟩ := (exists_iff e a).mpr ok
  exact ⟨x,limited_run.1,linked e a,h,split e cash _,settled e cash⟩

theorem deterministic (e : Edit) (cash : Nat) {a b x y s t}
    (p : Replay e cash a x s) (q : Replay e cash b y t) :
    a = b ∧ x = y ∧ s = t := by
  obtain ⟨u,v⟩ := unique e p.interest q.interest
  exact ⟨u,v,Except.ok.inj (p.sale.symm.trans q.sale)⟩

def decrease : Edit := ⟨1100,false,by decide⟩
def increase : Edit := ⟨3100,false,by decide⟩
def fractional : Edit := ⟨1600,true,by decide⟩

theorem reduced : ∃ x, Replay decrease 300 ⟨some 2,some 3,3,3⟩ x ⟨0,300,0,⟨0,700⟩⟩ :=
  (replay ..).mpr ⟨⟨rfl,rfl,rfl⟩,rfl⟩

theorem raised : ∃ x, Replay increase 300 ⟨some 2,some 4,5,5⟩ x ⟨300,0,0,⟨1700,1000⟩⟩ :=
  (replay ..).mpr ⟨⟨rfl,rfl,rfl⟩,rfl⟩

theorem gap (cash : Nat) : assess fractional = .error .rounding ∧
    ¬ ∃ a x s, Replay fractional cash a x s := by
  refine ⟨rfl,?_⟩
  rintro ⟨a,x,s,h⟩
  exact failure fractional (err := .rounding) rfl ⟨a,x,h.interest⟩

theorem separate :
    (pool increase).distribute 300
      (choose {sarbash with agreedPriority := true} ⟨some 100,.prohibited⟩ .priority) =
        .ok ⟨200,100,0,⟨1800,900⟩⟩ ∧
    (pool increase).distribute 300 (choose sarbash ⟨some 100,.prohibited⟩ .priority) =
        .ok ⟨300,0,0,⟨1700,1000⟩⟩ := ⟨rfl,rfl⟩

end Obligations.Audit.BookEarlySale
