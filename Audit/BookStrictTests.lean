import Audit.BookRawTests
import Audit.BookStrictDates
namespace Obligations.Audit.BookStrict
open AssignedSetoff
open Surety (Moment)
open Subsidiary (Portion)
variable {P : Type} [DecidableEq P]
set_option maxHeartbeats 1500000
set_option maxRecDepth 8192

open BookOverdue (day)

def file (n m cap : Nat) (basis : Moment) : Input Nat :=
  let make := fun (id : String) (a b units : Nat) (t : Moment) =>
    Discharge.Duty.mk {schedule := ⟨⟨id,id,"e",a,b,t⟩,t,units,[],[],day 20⟩} true
  let counter := make "a" 20 10 n basis
  let passive := make "b" 10 20 m (day 1)
  let book : Discharge.Book String Nat := {duties := [counter,passive]}
  let notice : Setoff.Notice Nat := {
    id := "n",active := {target := counter.target,subject := .money "R",term := .onDemand none},
    passive := {target := passive.target,subject := .money "R",term := .dated [⟨day 5,m⟩]},
    declarant := 10,recipient := 30,delivery := .received 20,limit := some cap}
  ⟨book,30,⟨day 20,book,[]⟩,⟨0,n⟩,⟨0,m⟩,notice,counter,basis,day 20⟩

theorem clean (n m cap : Nat) (t : Moment) :
    lawful (file n m cap t) (file n m cap t).prior := by
  exact ⟨fun _ => rfl,.initial⟩


def amount (e : Except Issue (Setoff.Result Nat)) := e.map (fun r => r.applied "n")

def test := file 60 75 55 (day 10)

theorem boundary :
    amount (strict test (some (day 10))) = .ok 0 ∧
    amount (recorded test .inclusive322 (some (day 10))) = .ok 55 ∧
    amount (strict test (some ⟨10,1⟩)) = .ok 55 := by
  exact ⟨rfl,rfl,rfl⟩

theorem gap :
    amount (review test ⟨some ⟨10,1⟩,some (day 10)⟩ (clean ..)) = .error (.notice .delivery) ∧
    amount (review test ⟨some (day 11),some ⟨10,1⟩⟩ (clean ..)) = .ok 55 := by
  exact ⟨rfl,rfl⟩
end Obligations.Audit.BookStrict
