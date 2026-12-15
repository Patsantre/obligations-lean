import Audit.BookProceedsEmpty
namespace Obligations.Audit.BookEarlySale
open Surety BookFill BookFill.ChargeTests
set_option maxRecDepth 12288
set_option maxHeartbeats 8000000

open PersonalLiquidationConsistency (Sequence)
variable (part objected intact yes : Bool) (seq : Sequence)
variable (e : Edit) (cash : Nat)

theorem revenue :
    (junior e cash ≤ 400 ↔ cash ≤ e.face - 700) ∧
    (junior e cash < 750 ↔ cash < e.face - 350) ∧
    (junior e cash < 1000 ↔ cash < e.face - 100) := by
  have := e.funded
  simp only [junior,allocation]
  omega

theorem amounts105 :
    (realized part objected intact yes seq e cash ↔ priced e ∧ cash ≤ e.face - 700) ∧
    (rerouted part objected intact yes seq e cash ↔ priced e ∧ cash < e.face - 350) ∧
    (documented (allocation e cash) ↔ cash < e.face - 100) := by
  obtain ⟨a,b,c⟩ := revenue e cash
  rw [fixed105,rerouted105,document_iff,a,b,c]
  exact ⟨Iff.rfl,Iff.rfl,Iff.rfl⟩

theorem interval105 (price : priced e) :
    ((¬ realized part objected intact yes seq e cash) ∧
      rerouted part objected intact yes seq e cash) ↔
    ∃ i, i < 349 ∧ cash = e.face - 699 + i := by
  have := e.funded
  obtain ⟨a,b,_⟩ := amounts105 part objected intact yes seq e cash
  rw [a,b,and_iff_right price,and_iff_right price]
  constructor
  · intro h
    exact ⟨cash - (e.face - 699),by omega,by omega⟩
  rintro ⟨i,hi,eq⟩
  omega

theorem examples :
    run105 decrease 400 = (true,true) ∧ run105 decrease 401 = (false,true) ∧
    run105 decrease 749 = (false,true) ∧ run105 decrease 750 = (false,false) ∧
    stage decrease 999 = .paid ∧ stage decrease 1000 = .absent ∧
    run105 fractional 300 = (false,false) := ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩

end Obligations.Audit.BookEarlySale
