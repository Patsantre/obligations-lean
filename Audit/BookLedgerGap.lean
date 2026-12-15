import Audit.BookLedgerIdentity
namespace Obligations.Audit.BookLedger
open BookFill Consistency Composition Paragraphs ParagraphSources RegistryIdentity BookReadings BookChronology BookSuretyPayment
set_option maxRecDepth 8192
set_option maxHeartbeats 3000000
open BookSemantic BookBeneficiary BookUnified BookFill.ChargeTests

abbrev SheetFor (a : Input) :=
  let z := a.history
  Full (Block.fields (tillBundle groupCase counter) String String
    (FinalValue (finish z.part z.objected z.intact z.yes z.seq)))

def result (a : Input) (d : Int) (o : SheetFor a) :=
  let z := a.history
  (∃ x w, Witness system a (x,w) ∧ x.delta = d) ∧
    single a.reading z.part z.objected z.intact z.yes z.seq d o

theorem list_exact (a : Input) (ha : model.admissible a) (d : Int) :
    d ∈ solutions a.history.rows ↔ ∃ o, result a d o := by
  rw [exhaustive a ha]
  constructor
  · rintro ⟨x,h,rfl⟩
    obtain ⟨w,test⟩ := realize a x h
    obtain ⟨o,b,_⟩ := (recover _ _ _ test).2.2
    exact ⟨o,⟨x,w,test,rfl⟩,b⟩
  rintro ⟨_,⟨x,w,h,e⟩,_⟩
  exact ⟨x,(recover _ _ _ h).1,e⟩

theorem same_iff (a : Input) (d e : Int) (o u : SheetFor a)
    (l : result a d o) (r : result a e u) : o = u ↔ d = e :=
  (identify _ _ _ _ _ _ _ _ _ _ _ _ _ (l.2.1 []) (r.2.1 [])).trans (and_iff_right rfl)

theorem gap105 (a : Input) (ha : model.admissible a) :
    system.gap a (some (.principal 420)) ↔
    ∃ d e o u, result a d o ∧ result a e u ∧ o ≠ u := by
  change model.gap a (.principal contribution) ↔ _
  rw [gap_iff a ha]
  simp only [openShare,List.any_eq_true,bne_iff_ne]
  constructor
  · rintro ⟨d,m,ne⟩
    have base : answer a.history.rows ∈ solutions a.history.rows :=
      (exhaustive a ha _).mpr ⟨_,realization a (BookSemantic.valid _ ha.2.2),rfl⟩
    obtain ⟨o,h⟩ := (list_exact _ ha _).mp m
    obtain ⟨u,g⟩ := (list_exact _ ha _).mp base
    exact ⟨_,_,o,u,h,g,fun e => ne ((same_iff _ _ _ _ _ h g).mp e)⟩
  rintro ⟨d,e,o,u,h,g,ne⟩
  by_cases one : d = answer a.history.rows
  · exact ⟨e,(list_exact _ ha _).mpr ⟨u,g⟩,fun t => ne ((same_iff _ _ _ _ _ h g).mpr (one.trans t.symm))⟩
  exact ⟨d,(list_exact _ ha _).mpr ⟨o,h⟩,one⟩

end Obligations.Audit.BookLedger
