import Audit.BookForfeitHistory
namespace Obligations.Audit.BookForfeit
open Penalty CurrencyClause
variable {K P : Type}

open BookFill BookFill.ChargeTests Consistency Composition
open BookCashBankTests (L over)
open BookAccessory (base)
set_option maxHeartbeats 3000000
set_option maxRecDepth 8192
local notation "J" => priceBlock String
local notation "T" => BookReadings.Terms.mk none IndependentGuarantee.AssignmentClause.prohibited
variable (y : Block.values J)

structure File where
  tariff : Tariff
  status : Nat → Liability
  entries : List Record

def invoiceDelay (b : Security.Position String String) (s : File) : Incident String String :=
  ⟨b.id,b.debtor,b.creditor,b.basis,fun _ => if b.due = 0 then none else some b.due,s.status⟩

def realizable (s : File) :=
  ∃ m, agrees (invoiceDelay (y .backing).1.principal s) s.tariff s.entries m

def checkFile (s : File) : Bool :=
  let i := invoiceDelay base s
  (candidates i s.entries).any fun ds => s.entries.all fun r =>
    charge i s.tariff r.period r.day (fun d => decide (d ∈ ds)) == r.expected

theorem file_iff (h : Block.solved T BookReadings.sarbash J (priceSource invoice true 50) y)
    (s : File) : realizable y s ↔ checkFile s = true := by
  obtain ⟨_,_,_,_,d,_,_⟩ := price_balance (L over) invoice true 50 T BookReadings.sarbash invoice_link y h
  change _ = 290 at d
  have eq : ∀ m, agrees (invoiceDelay (y .backing).1.principal s) s.tariff s.entries m =
      agrees (invoiceDelay base s) s.tariff s.entries m := by
    intro m
    simp only [agrees,charge,tally,Incident.bases,resolve,invoiceDelay,d,base]
  unfold realizable
  simp only [eq]
  rw [sufficient]
  simp [checkFile,List.any_eq_true,List.all_eq_true,agrees]

end Obligations.Audit.BookForfeit
