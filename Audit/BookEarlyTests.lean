import Audit.BookEarlyTable
namespace Obligations.Audit.BookEarly
open Consistency Composition

open PaymentAllocation RecipientPayment SplitTransferAccrual InstallmentTender TimingOfSale
variable {K P I : Type} {s : Sales K P I}
private def sales : Sales Nat Nat Unit := ⟨1,2,⟨1,(),1,5,.unsecured⟩,⟨2,(),1,5,.unsecured⟩,by decide⟩
private def start : State sales := opening ⟨sales.opening,{costs := 10},{}⟩ ⟨5,0⟩
private def terms : Terms Nat where
  dueDay _ := 5
  episode _ := 1
  currency := 1
  district := 2
  rates := {depositsFrom := 1,keyFrom := 2,ruble := 1,year := fun _ => .common,
            deposits := fun _ _ _ => none,keyRate := fun _ => some 0}
  liable _ _ := .liable
  installments _ face := [⟨5,min face 50⟩,⟨8,face - min face 50⟩]
  covers := by intro i face; simp; omega

private def receipt (day cash : Nat) : SplitTransferBook.Transfer :=
  ⟨⟨day,0⟩,⟨cash,3⟩,⟨.dated 5 5,.unsecured,.unsecured,fun _ => false,.atPayment .first⟩⟩

private def evidence (policy : EarlyPolicy) (limit : Nat) : Evidence :=
  ⟨fun _ => 5,fun _ => policy,fun _ => limit⟩


def intervals : Starts :=
  ⟨fun _ n => n - 2,fun _ n => by dsimp; omega,fun _ x y h => by dsimp; omega⟩

def exampleResult (w : Starts) (p : EarlyPolicy) (limit day : Nat) :=
  match run w start terms [(receipt 5 30,evidence p 0),(receipt day 60,evidence p limit)] with
  | .ok (_,b) => some (b.accounts.debt .first).principal
  | .error _ => none

#guard exampleResult point (.betweenBusinesses none) 0 6 == none
#guard exampleResult intervals (.betweenBusinesses none) 0 6 == some 20
#guard exampleResult intervals (.betweenBusinesses none) 29 5 == none
#guard exampleResult intervals (.betweenBusinesses none) 30 5 == some 20
#guard exampleResult intervals (.ordinary none) 0 5 == some 20

theorem two_dates :
    available intervals .first 6 start terms = 100 ∧ dueNow start terms 6 .first = 50 ∧
    available intervals .first 5 start terms = 50 ∧ dueNow start terms 5 .first = 50 :=
  ⟨rfl,rfl,rfl,rfl⟩

theorem examples :
    let w := PerformanceTerm.Window.mk 6 8 (by decide)
    timing {} ⟨false,false⟩ w 5 = some .permittedEarly ∧
    timing {} ⟨true,true⟩ w 5 = some .earlyWithoutRight ∧
    timing {permission := some .custom} ⟨true,true⟩ w 5 = some .permittedEarly ∧
    timing {} ⟨true,false⟩ w 5 = none ∧
    timing {} ⟨true,false⟩ w 6 = some .withinPeriod := by
  exact ⟨rfl,rfl,rfl,rfl,rfl⟩

end Obligations.Audit.BookEarly
