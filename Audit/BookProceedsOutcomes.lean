import Audit.BookProceedsExact
import Audit.BookProceedsPaid
namespace Obligations.Audit.BookEarlySale
open Surety BookFill BookFill.ChargeTests
set_option maxRecDepth 12288
set_option maxHeartbeats 8000000

open PersonalLiquidationConsistency (Sequence)
variable (part objected intact yes : Bool) (seq : Sequence)
variable (e : Edit) (cash : Nat)
local notation "D" => allocation e cash

def priced (e : Edit) := ∃ a, verified e a

def rerouted :=
  ∃ r a acct, rebuild D = some r ∧ PathOK r ∧
    linkedAt r part objected intact yes seq e cash a acct

theorem readyToSell (live : junior e cash < 1000) : cash < e.face - 100 := by
  have funded := e.funded
  change min 1000 (cash - (e.face - 1100)) < 1000 at live
  omega

theorem fixed105 :
    realized part objected intact yes seq e cash ↔ priced e ∧ junior e cash ≤ 400 := by
  constructor
  · rintro ⟨a,_,_,_,path,z,h⟩
    exact ⟨⟨a,((replay ..).mp ⟨z,h⟩).1⟩,(old_iff ..).mp path⟩
  rintro ⟨⟨a,h⟩,bound⟩
  obtain ⟨acct,v,m⟩ := paper e cash (by omega)
  exact ⟨a,acct,certify _ _ _ _ _ _ _ _ _ h (readyToSell e cash (by omega)) v m
    ((old_iff ..).mpr bound)⟩

theorem rerouted105 :
    rerouted part objected intact yes seq e cash ↔ priced e ∧ junior e cash < 750 := by
  constructor
  · rintro ⟨r,a,_,hr,ok,_,_,path,z,h⟩
    exact ⟨⟨a,((replay ..).mp ⟨z,h⟩).1⟩,(rebuilt_iff ..).mp ⟨r,hr,ok,path⟩⟩
  rintro ⟨⟨a,h⟩,bound⟩
  obtain ⟨acct,v,m⟩ := paper e cash bound
  obtain ⟨r,hr,ok,path⟩ := (rebuilt_iff e cash).mpr bound
  exact ⟨r,a,acct,hr,ok,certifyAt _ _ _ _ _ _ _ _ _ _ ok h
    (readyToSell e cash (by omega)) v m path⟩

theorem repair105 :
    (¬ realized part objected intact yes seq e cash) ∧ rerouted part objected intact yes seq e cash ↔
      priced e ∧ 400 < junior e cash ∧ junior e cash < 750 := by
  rw [fixed105,rerouted105]
  constructor
  · rintro ⟨no,ok,h⟩
    exact ⟨ok,Nat.lt_of_not_ge (fun le => no ⟨ok,le⟩),h⟩
  rintro ⟨ok,b,h⟩
  exact ⟨fun old => Nat.not_le_of_gt b old.2,ok,h⟩

theorem paidOff (lo : 750 ≤ junior e cash) (hi : junior e cash < 1000) :
    documented D ∧ linkData D 0 ∧
      ¬ ∃ r, PathOK r ∧ pathLink r limited D provedIV 5 endDate enteredIV examined := by
  have b := (amounts e cash).2.1
  have zero : successor e cash = 0 := by have := (amounts e cash).2.2; omega
  have data := hasAmount e cash hi
  rw [zero] at data
  refine ⟨evidenceOf _ (paidDoc _ (by omega) (by omega)),data,?_⟩
  rintro ⟨r,h,p⟩
  exact Nat.ne_of_gt h.positive (linkedAmount r data p)

theorem noResale (h : junior e cash = 1000) :
    (D).remaining.surety = 0 ∧ ¬ ResaleOK limited D provedIV 5 endDate ∧ rebuild D = none := by
  have z := (amounts e cash).2.1
  rw [h] at z
  have eq : rebuild D = rebuild (sample (D).remaining.surety) := rfl
  rw [z] at eq
  exact ⟨z,fun bad => Nat.ne_of_gt bad.positive z,eq⟩

end Obligations.Audit.BookEarlySale
