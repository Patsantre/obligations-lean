import Audit.BookTraceLoanDueReadings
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

namespace Atlas
open Versions.Catalog Identity

def answers (g : Question → Reply) (x : Net.Row) :=
  Net.faithful x ∧ ∃ n, Witness SuretyConsistency.filingModel x.query n ∧
    g (issue x.query) = decisionOf n ∧
    x.result.confirmed ≤ n ∧ n ≤ x.result.confirmed + x.result.undecided

def resolves (g : Question → Reply) (form : Desk.Form Party Bank) (c : Contract) :=
  ∃ x, Due.linked form c x ∧ answers g x

theorem resolves_exact (g : Question → Reply) (soundness : sound g)
    (form : Desk.Form Party Bank) (c : Contract) :
    resolves g form c ↔ Due.ready form c = true := by
  rw [Due.ready_exact]
  constructor
  · rintro ⟨_,⟨⟨o,e,_⟩,_⟩,_⟩
    exact ⟨o,e⟩
  rintro ⟨o,e⟩
  obtain ⟨q,a,valid,faithful⟩ := Due.from_report _ _ _ e
  obtain ⟨n,w,reply⟩ := soundness (issue q) valid
  refine ⟨⟨q,o.result⟩,⟨⟨o,e,rfl⟩,a⟩,faithful,n,w,reply,?_⟩
  change minimum q = o.result.confirmed ∧ maximum q = o.result.confirmed + o.result.undecided at faithful
  exact ⟨Nat.le_trans (Nat.le_of_eq faithful.1.symm) w.1.1,
    Nat.le_trans w.1.2 (Nat.le_of_eq faithful.2)⟩

theorem both (g : Question → Reply) (soundness : sound g)
    (form : Desk.Form Party Bank) (c : Contract) (h : Due.ready form c = true) :
    resolves g form c ∧ ∀ r, resolves g form (Timing.project r c) :=
  ⟨(resolves_exact _ soundness ..).mpr h,fun r =>
    (resolves_exact _ soundness ..).mpr (Due.both _ _ h r)⟩

theorem unique {form : Desk.Form Party Bank} {c : Contract} {x y : Net.Row}
    (a : Due.linked form c x) (b : Due.linked form c y) : x = y := by
  obtain ⟨⟨o,e,f⟩,u⟩ := a
  obtain ⟨⟨p,h,s⟩,v⟩ := b
  cases Except.ok.inj (e.symm.trans h)
  cases x
  cases y
  cases Option.some.inj (u.symm.trans v)
  cases f.symm.trans s
  rfl
end Atlas
end Capital
end OriginTrace
end Obligations.Audit.BookFill.Intake
