import Audit.BatchStatement

namespace Obligations.Audit.BatchWireDossier
open Consistency Composition BatchWires WireConsistency WireTransferParagraphs
open Surety (Moment)
variable {I P : Type} [DecidableEq P]
variable (reading : Reading) (cut : Moment) (reg : Register P) (docs : List String)

def report (id : String) : Option (Outcome String) :=
  if id ∈ ids reg docs then some (bankResult (view (reg.lookup id) reading cut.day)) else none

def gaps := (ids reg docs).filter (fun k => (legalDay (reg.lookup k).wire reading).isNone)

theorem exact (id : String) (o : Outcome String) :
    report reading cut reg docs id = some o ↔ (∃ d ∈ docs, reg.operation d = id) ∧
      Witness bank (view (reg.lookup id) reading cut.day) o := by
  rw [bank_result_exact _ (by simp [view,Moment.before]),← List.mem_map,← member]
  unfold report ids
  split <;> simp_all [eq_comm]

theorem gap_iff (id : String) :
    id ∈ gaps reading reg docs ↔
      ∃ o, report reading cut reg docs id = some o ∧ o.day = none ∧ o.debts = none := by
  simp only [gaps,List.mem_filter,report]
  by_cases mem : id ∈ ids reg docs
  · cases h : legalDay (reg.lookup id).wire reading <;>
      simp [mem,bankResult,view,h]
  · simp [mem]

theorem closed : gaps reading reg docs = [] ↔ complete reading reg docs := by
  constructor
  · intro empty id mem absent
    have m : id ∈ gaps reading reg docs := List.mem_filter.mpr ⟨mem,by simp [absent]⟩
    rw [empty] at m
    contradiction
  · intro all
    cases e : gaps reading reg docs with
    | nil => rfl
    | cons h t =>
      have m : h ∈ gaps reading reg docs := by rw [e]; exact .head _
      obtain ⟨mem,unknown⟩ := List.mem_filter.mp m
      cases d : legalDay (reg.lookup h).wire reading with
      | none => exact False.elim (all h mem d)
      | some => simp [d] at unknown

theorem same_bank (id : String) (mem : id ∈ ids reg docs)
    (same : (reg.lookup id).wire.payerBank = (reg.lookup id).wire.creditorBank) :
    id ∈ gaps .sarbash reg docs ∧ id ∉ gaps .plenum54 reg docs ∧
    ∃ o, report .sarbash cut reg docs id = some o ∧
      o.place = (reg.lookup id).wire.creditorOffice ∧ o.day = none ∧ o.debts = none := by
  obtain ⟨g,p⟩ := withinBank_readings _ same
  refine ⟨List.mem_filter.mpr ⟨mem,by simp [g]⟩,?_,?_⟩
  · simp [gaps,List.mem_filter,p]
  refine ⟨bankResult (view (reg.lookup id) .sarbash cut.day),by simp [report,mem],rfl,g,?_⟩
  simp [bankResult,view,g]

theorem numerical (s : BatchIdentityFields.Archive P) (req : I → BatchIdentityFields.Request P)
    (a : Assessment (BatchParagraphs.Input P) Unit)
    (valid : (BatchWireRegistry.base s req cut reading reg docs).admissible a)
    (check : ∀ xs, BatchTimeline.replay a.history.2 a.history.1 (events reading cut.day reg docs) = some xs →
      BatchWireRegistry.aligned cut reading reg docs a xs) :
    (∃ x, Witness (BatchWireRegistry.model s req cut reading reg docs) a x) ↔
      gaps reading reg docs = [] := by
  rw [closed]
  exact ⟨fun ⟨_,w⟩ => w.1.2.1,fun known =>
    BatchWireRegistry.realizable s req cut reading reg docs a ⟨valid,known,check⟩⟩

end Obligations.Audit.BatchWireDossier
