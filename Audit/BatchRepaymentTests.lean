import Audit.BatchRepayments
import Audit.BatchTitleTests

namespace Obligations.Audit.BatchRepaymentTests
open Consistency Composition BatchPayments BatchTitleBook BatchHandoverTests
open BatchRepayments (follow unlinked complete)
open BatchTimelineTests (answer fresh)
open BatchSettlementTests (input)
open BatchTimingTests (standard)
open BatchLiabilityTests (seen)
open BatchFieldTests (one)

def source (k : String) : BatchRepayments.Payment String :=
  match k with
  | "1" => ⟨"наличные","Д","плательщик",7,400⟩
  | "2" => ⟨"наличные","Д","плательщик",8,500⟩
  | "до" => ⟨"наличные","Д","плательщик",5,1⟩
  | "день" => ⟨"наличные","Д","плательщик",6,2⟩
  | "чужой" => ⟨"наличные","Д","К",7,4⟩
  | "нет" => ⟨"нет","Д","плательщик",7,8⟩
  | "банк" => ⟨"наличные","Д","плательщик",7,16⟩
  | "проводка" => ⟨"банк","Д","плательщик",7,32⟩
  | _ => ⟨"наличные","другой","плательщик",7,64⟩

def ids := ["1","до","день","2","чужой","1","нет","банк","проводка","другой","2"]
def receipts (d : Nat) := follow plan docs d source ids
def ledger (d : Nat) := book (receipts d) plan (BatchWires.unique docs) [answer,result]
def separate (d : Nat) := sum (unlinked plan docs d source) (BatchWires.unique ids)

theorem filtered :
    receipts 6 "наличные" = [] ∧ receipts 7 "наличные" = [400] ∧
    receipts 8 "наличные" = [400,500] ∧ receipts 8 "банк" = [] ∧
    separate 7 = 627 ∧ separate 8 = 127 := ⟨rfl,rfl,rfl,rfl,rfl,rfl⟩

theorem outcome : ∃ x, Witness mixed input ([answer,result],x) ∧
    (∀ d, complete plan docs d source ids input [answer,result] x) ∧
    sum Row.remaining (ledger 7) = 350 ∧ sum Row.remaining (ledger 8) = 0 ∧
    sum Row.repaid (ledger 8) = 750 ∧ sum Row.excess (ledger 8) = 150 ∧
    sum Row.repaid (ledger 8) + sum Row.excess (ledger 8) + separate 8 = 1027 := by
  obtain ⟨x,_,w,_⟩ := combined
  have all := fun d => BatchRepayments.agree plan docs d source ids standard seen .sarbash
    fresh one input [answer,result] x w
  exact ⟨x,w,all,rfl,rfl,rfl,rfl,(all 8).2⟩

end Obligations.Audit.BatchRepaymentTests
