import Audit.BookTraceLoanDueLaw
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

namespace Due
variable {I : Type} (fs : I → Desk.Form Party Bank) (held : I → Bool)
  (test : (I → Cash → Nat) → Bool) (ids : List I)

def universal (C : (I → Cash → Nat) → Prop) :=
  exactFamily fs held (fun h : History fs => h.val.1) (fun h => h.val.2) C

theorem test_all (cover : ∀ i, i ∈ ids) :
    testCash fs held ids test = true ↔ universal fs held (fun x => test x = true) := by
  rw [universal,all_histories,testCash,Bool.and_eq_true,primary105 _ _ _ cover]

def observe (f : Desk.Form Party Bank) (c : Contract) : Option Net.Row := do
  let o ← (extract f c).toOption
  let q ← ask c f
  return ⟨q,o.result⟩

theorem observe_exact (f : Desk.Form Party Bank) (c : Contract) :
    Net.checkRow (observe f c) = true ↔ accepted f c := by
  cases h : extract f c with
  | error e => simp [observe,accepted,h,Except.toOption,Net.checkRow,bind,Option.bind]
  | ok o =>
    obtain ⟨q,a,_,b⟩ := from_report _ _ _ h
    simp [observe,accepted,h,a,Except.toOption,Net.checkRow,bind,Option.bind,pure]
    exact b
end Due

namespace Example

theorem every_report : Due.universal forms1 (fun _ => false) (fun _ => True) :=
  (Due.all_histories ..).mpr ⟨accepted,trivial⟩

theorem every_future : Due.universal Future.docs (fun _ => false) (fun _ => True) :=
  (Due.all_histories ..).mpr ⟨Future.base,trivial⟩

theorem every_shifted : Due.universal Shifted.docs (fun _ => false) (fun _ => True) :=
  (Due.all_histories ..).mpr ⟨Shifted.base,trivial⟩

end Example
end Capital
end OriginTrace
end Obligations.Audit.BookFill.Intake
