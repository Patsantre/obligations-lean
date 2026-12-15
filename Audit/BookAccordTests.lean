import Audit.BookPaperTests
import Obligations.Accord
namespace Obligations.Audit.BookAccord
open Accord BookOverdue

def finish (x y : Nat) (registered : Bool) :=
  let v : Transfer Nat Nat := {
    fromParty := 10,toParty := 20,item := 1,offered := day 0,tendered := .pending,conforms := .pending,
    received := some (day x,.pending), titleRegistered := some (day y,.pending)}
  (v.completion (if registered then .onRegisteredTitle else .onReceipt) (day (max x y))).map
    (fun p => p.1.day)

theorem laterDate (x y : Nat) (registered : Bool) :
    finish x y registered = some (if registered then max x y else x) := by
  cases registered
  · rfl
  · change some ((if (day x).before (day y) then day y else day x).day) = some (max x y)
    simp [day,Surety.Moment.before]
    split <;> simp <;> omega
end Obligations.Audit.BookAccord
