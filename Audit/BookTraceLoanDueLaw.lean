import Audit.BookTraceLoanDueFile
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
variable {I J : Type} (fs : I → Desk.Form Party Bank) (held : I → Bool)
  (atFile : J → I) (cs : J → Contract) (C : (I → Cash → Nat) → Prop)

def accepted (f : Desk.Form Party Bank) (c : Contract) := ∃ o, extract f c = .ok o

def linked (f : Desk.Form Party Bank) (c : Contract) (x : Net.Row) :=
  (∃ o, extract f c = .ok o ∧ o.result = x.result) ∧ ask c f = some x.query

theorem admissible {f : Desk.Form Party Bank} {c : Contract} {x : Net.Row} (h : linked f c x) :
    SuretyConsistency.filingModel.admissible x.query := by
  obtain ⟨⟨o,ok,_⟩,q⟩ := h
  obtain ⟨u,e,v,_⟩ := from_report _ _ _ ok
  rw [Option.some.inj (q.symm.trans e)]
  exact v

def exactFamily :=
  ∃ rows : J → Net.Row,
    (∀ j, linked (fs (atFile j)) (cs j) (rows j) ∧ Net.faithful (rows j)) ∧
    Allocated.joint fs held atFile (fun j => Linked.brief (fs (atFile j)) (cs j))
      (fun _ => ()) (fun j => (rows j).query) (fun j => (rows j).result) C

theorem family_exact :
    exactFamily fs held atFile cs C ↔
      reconstructed fs held sarbash ∧ C (OriginTrace.totals fs) ∧
      ∀ j, accepted (fs (atFile j)) (cs j) := by
  constructor
  · rintro ⟨rows,ok,h⟩
    obtain ⟨base,money,_⟩ := (Allocated.joint_exact _ _ _ _ _ _ _ _
      (fun j => admissible (ok j).1)).mp h
    refine ⟨base,money,?_⟩
    intro j
    obtain ⟨o,e,_⟩ := (ok j).1.1
    exact ⟨o,e⟩
  rintro ⟨base,money,all⟩
  have found (j) : ∃ x, linked (fs (atFile j)) (cs j) x ∧ Net.faithful x := by
    obtain ⟨o,e⟩ := all j
    obtain ⟨q,a,_,b⟩ := from_report _ _ _ e
    exact ⟨⟨q,o.result⟩,⟨⟨o,e,rfl⟩,a⟩,b⟩
  let rows := fun j => (found j).choose
  have ok (j) : linked (fs (atFile j)) (cs j) (rows j) ∧ Net.faithful (rows j) :=
    (found j).choose_spec
  exact ⟨rows,ok,(Allocated.joint_exact _ _ _ _ _ _ _ _ (fun j => admissible (ok j).1)).mpr
    ⟨base,money,Net.shared rows (fun j => (ok j).2)⟩⟩

abbrev History := {p : I × Contract // accepted (fs p.1) p.2}

theorem all_histories :
    exactFamily fs held (fun h : History fs => h.val.1) (fun h => h.val.2) C ↔
      reconstructed fs held sarbash ∧ C (OriginTrace.totals fs) :=
  (family_exact ..).trans ⟨fun h => ⟨h.1,h.2.1⟩,fun h => ⟨h.1,h.2,fun j => j.property⟩⟩

end Due
end Capital
end OriginTrace
end Obligations.Audit.BookFill.Intake
