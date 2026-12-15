import Audit.BookTraceLoanNetTogether
namespace Obligations.Audit.BookFill.Intake
open Consistency Composition Paragraphs ParagraphSources RegistryIdentity BookReadings BookChronology
open BookSuretyPayment
open Surety (Moment ConsecutivePayments PostedPayments)
variable {Id Party : Type} [DecidableEq Id] [DecidableEq Party]

namespace OriginTrace
open Origin Versions
variable {Bank : Type} [DecidableEq Bank] (z : Packet Party Bank)
set_option maxHeartbeats 800000
set_option maxRecDepth 8192


namespace Capital
open Surety.Deadline Surety.Lifecycle

namespace Net
open Surety BookBands Linked
variable (l : Loan String Party) (day : Nat) (m : Moment) (bs : List Tranche)

abbrev Acc := MProd Amounts (MProd Nat Amounts)
def addSlice (r : Acc) (a : Slice) : Acc :=
  ⟨⟨r.1.principal + a.confirmed.principal,r.1.interest + a.confirmed.interest⟩,
    r.2.1 + a.actual.total,
    ⟨r.2.2.principal + a.confirmed.principal + a.unresolved.principal,
      r.2.2.interest + a.confirmed.interest + a.unresolved.interest⟩⟩

def scanSlices (r : Acc) : Except Problem Acc :=
  forIn bs r (fun t z => do
    let a ← l.slice t day
    pure (.yield (addSlice z a)))

def matchesPart (b : Tranche) (a : Slice) :=
  a.confirmed = ⟨(detailedPart l day m b).confirmed,0⟩ ∧
  a.unresolved = ⟨(detailedPart l day m b).undecided,0⟩

def partsAgree := ∀ b ∈ bs, ∃ a, l.slice b day = .ok a ∧ matchesPart l day m b a

theorem scan_exact (h : partsAgree l day m bs) (r : Acc) :
    ∃ main, scanSlices l day bs r =
      .ok ⟨⟨r.1.principal + lowerTotal l day m bs,r.1.interest⟩,main,
        ⟨r.2.2.principal + upperTotal l day m bs,r.2.2.interest⟩⟩ := by
  induction bs generalizing r with
  | nil => exact ⟨r.2.1,rfl⟩
  | cons b bs ih =>
    obtain ⟨a,ok,firm,extra⟩ := h b (by simp)
    obtain ⟨main,e⟩ := ih (fun t mem => h t (List.mem_cons_of_mem _ mem)) (addSlice r a)
    have step : scanSlices l day (b::bs) r = scanSlices l day bs (addSlice r a) := by
      unfold scanSlices
      rw [List.forIn_cons]
      simp only [ok]
      rfl
    refine ⟨main,?_⟩
    rw [step,e]
    simp only [addSlice,firm,extra,lowerTotal,upperTotal,cost,upper,Nat.add_zero,Nat.add_assoc]

end Net

end Capital
end OriginTrace
end Obligations.Audit.BookFill.Intake
