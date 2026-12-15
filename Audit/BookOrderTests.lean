import Audit.BookOrderDecision
namespace Obligations.Audit.BookFill.Sales.Timed.OrderAudit
open Consistency Composition BookReadings BookChronology Identity Events Surety Origin
variable {P I K : Type} [DecidableEq P]
open ChargeTests BookSanctionTests
set_option maxRecDepth 8192
set_option maxHeartbeats 3500000

def raw : Input String := ⟨debtOf limited,limited.suretyPayment.day,endDate,8,4,provedIV⟩
def one (_ : Unit) := raw
def indexOf (_ : Unit) (x : Lot) := x.id
variable (delta : Observed) (same first : Bool)
local notation "J" => Archive.journal (eventFile policy delta same first)

noncomputable def sample (_ : Unit) :=
  forget (certifiedCase policy delta same first 100 .deathFirst (.inr (.inr rfl)) checked)

theorem sample_filed (f : Policy String) : filed (sample delta same first) f one := by
  intro i
  have p : (applyPolicy (fun i => (sample delta same first i).trial) f i).book.p = limited :=
    Eq.refl limited
  have t : (applyPolicy (fun i => (sample delta same first i).trial) f i).book.cut = endDate :=
    Eq.refl endDate
  have day : (applyPolicy (fun i => (sample delta same first i).trial) f i).book.day = 8 :=
    Eq.refl 8
  dsimp only
  rw [p,t,day]
  refine ⟨rfl,rfl,rfl,rfl,rfl,rfl,?_⟩
  rw [entryAt]
  apply congrArg some
  exact row_eq raw id limited (reportAt same) (fun _ => first)

theorem computed_example :
    check J (receipts same) one indexOf [()] (fun _ _ => true) = some true := by
  cases same <;> cases first <;> rfl

theorem example105 (f : Policy String) :
    shared (sample delta same first) indexOf f (fun _ _ => True) := by
  have test := (check105 _ indexOf _ _ [()] (fun _ _ => true) (sample_filed delta same first f)
    (by intro i; cases i; simp)).mp (computed_example delta same first)
  simpa using test

theorem reads :
    parse J (receipts same) raw =
      some ⟨limited,reportAt same,if same && first then 1200 else 300⟩ := by
  cases same <;> cases first <;> rfl

example : verify (eventFile policy delta false false).journal (receipts true) one indexOf [()] =
    some true := by rfl

example : verify (eventFile policy delta true true).journal (receipts false) one indexOf [()] =
    some false := by rfl

example : verify {J with sales := []} (receipts same) one indexOf [()] = none := by
  cases same <;> cases first <;> rfl
end Obligations.Audit.BookFill.Sales.Timed.OrderAudit
