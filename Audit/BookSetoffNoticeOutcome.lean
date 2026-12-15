import Audit.BookSetoffNoticeRegistry
import Audit.BookLedgerTests
namespace Obligations.Audit.BookSetoffNotice
open AssignedSetoff
open Surety (Moment)
set_option maxRecDepth 8192
set_option maxHeartbeats 2000000

open BookLedger BookSemantic BookFill BookFill.ChargeTests Consistency
set_option maxHeartbeats 3500000

abbrev View := Nat × List Setoff.Match × Nat × Nat

def view (a : Input) (o : SheetFor a) : View :=
  let z := a.history
  let row := endAt z.part z.objected z.intact z.yes z.seq o
  (row .posting,row .bar,row .assigned)

def sameDocument (a : Input) :=
  let z := a.history
  aligned (finish z.part z.objected z.intact z.yes z.seq)

theorem forced105 (a : Input) (d : Int) (o : SheetFor a) (h : result a d o) :
    sameDocument a ∧ view a o = (0,[],0,700) := by
  obtain ⟨doc,p,b,s⟩ := common105 _ _ _ _ _ _ _ _ _ ((posted_iff ..).mp (h.2.1 []))
  exact ⟨doc,Prod.ext p (Prod.ext b s)⟩

theorem attainable105 (a : Input) (ha : system.admissible a) (v : View) :
    (∃ d o, result a d o ∧ sameDocument a ∧ view a o = v) ↔ v = (0,[],0,700) := by
  constructor
  · rintro ⟨d,o,h,_,rfl⟩
    exact (forced105 a d o h).2
  rintro rfl
  obtain ⟨⟨x,w⟩,h⟩ := BookLedger.joint105 a ha
  obtain ⟨o,valid,_⟩ := (recover a x w h).2.2
  have ok : result a x.delta o := ⟨⟨x,w,h,rfl⟩,valid⟩
  exact ⟨x.delta,o,ok,forced105 a _ _ ok⟩

theorem independent105 (a : Input) (ha : system.admissible a) :
    system.gap a (some (.principal 420)) ↔
      ∃ d e o u, result a d o ∧ result a e u ∧ o ≠ u ∧ view a o = view a u := by
  rw [gap105 a ha]
  constructor
  · rintro ⟨d,e,o,u,h,g,ne⟩
    exact ⟨d,e,o,u,h,g,ne,(forced105 a d o h).2.trans (forced105 a e u g).2.symm⟩
  · rintro ⟨d,e,o,u,h,g,ne,_⟩
    exact ⟨d,e,o,u,h,g,ne⟩

theorem distinct105 :
    let a := BookSemantic.sample .author [BookUnified.firstRecord]
    ∃ o u, result a 15 o ∧ result a 25 u ∧ o ≠ u ∧
      view a o = (0,[],0,700) ∧ view a u = (0,[],0,700) := by
  let a := BookSemantic.sample .author [BookUnified.firstRecord]
  obtain ⟨o,ho⟩ := (list_exact a (BookSemantic.nonempty .author) 15).mp (by decide)
  obtain ⟨u,hu⟩ := (list_exact a (BookSemantic.nonempty .author) 25).mp (by decide)
  exact ⟨o,u,ho,hu,fun eq => (by decide : (15 : Int) ≠ 25) ((BookLedger.same_iff a _ _ o u ho hu).mp eq),
    (forced105 a _ o ho).2,(forced105 a _ u hu).2⟩
end Obligations.Audit.BookSetoffNotice
