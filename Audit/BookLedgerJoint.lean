import Audit.BookLedgerSheet
namespace Obligations.Audit.BookLedger
open BookFill Consistency Composition Paragraphs ParagraphSources RegistryIdentity BookReadings BookChronology BookSuretyPayment
set_option maxRecDepth 8192
set_option maxHeartbeats 3000000
open BookSemantic BookReadingCase

def recorded (a : Input) (x : Allocation) (w : Work) :=
  let z := a.history
  ∃ o, single a.reading z.part z.objected z.intact z.yes z.seq x.delta o ∧
    workAt z.part z.objected z.intact z.yes z.seq o = w ∧
    bankAt o .bank = x.delta ∧ bankAt o .principal = (x.share 420 : Int) ∧
    linked a.reading z.part z.objected z.intact z.yes z.seq o

def system := { BookReadingCase.combined with
  possible := fun a result => BookReadingCase.combined.possible a result ∧ recorded a result.1 result.2}

theorem realize (a : Input) (x : Allocation) (h : realizes a x) :
    ∃ w, Witness system a (x,w) := by
  let z := a.history
  have bounds := (BookCoercion.verified_exact ..).mp h.1.1
  obtain ⟨o,all⟩ := (single105 a.reading z.part z.objected z.intact z.yes z.seq x.delta).mpr bounds
  have ok := (posted_iff ..).mp (all.1 [])
  have ledger := every _ _ _ _ _ _ _ _ _ ok
  obtain ⟨_,bank,principal,court⟩ := decode _ _ _ _ _ _ _ _ _ ok
  obtain ⟨w,hw⟩ := lift_witness a x h
  have eq : x.delta + (x.share 420 : Int) = 50 := h.2 .split _ _ ⟨rfl,rfl⟩
  refine ⟨workAt z.part z.objected z.intact z.yes z.seq o,⟨⟨h.1,hw.1.2.1,ledger.1⟩,o,all,rfl,bank,?_,ledger⟩,?_⟩
  · rw [principal]
    change 50 - x.delta = (x.share 420 : Int)
    omega
  intro r c v rule
  cases c
  · have old : Int.ofNat (w .court) = v := hw.2 r none v rule
    rw [(BookReadingCase.project _ _ _ hw).2] at old
    exact (congrArg Int.ofNat court).trans old
  · exact hw.2 r _ v rule

theorem recover (a : Input) (x : Allocation) (w : Work) (h : Witness system a (x,w)) :
    realizes a x ∧ w .court = amount a.reading ∧ recorded a x w :=
  let hw := BookReadingCase.project a x w ⟨h.1.1,h.2⟩
  ⟨hw.1,hw.2,h.1.2⟩

theorem joint105 : JointlyRealizable system := by
  intro a ha
  obtain ⟨w,h⟩ := realize a _ (realization a (BookSemantic.valid _ ha.2.2))
  exact ⟨_,h⟩

theorem compatible105 : Compatible system := joint_implies_compatible _ joint105

end Obligations.Audit.BookLedger
