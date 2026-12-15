import Audit.BookPositiveTransfer
import Audit.BookLedgerGap
namespace Obligations.Audit.BookPositive
open BookFill BookFill.Intake BookReadings AssignedSetoff
open Surety (Moment)
set_option maxRecDepth 8192
set_option maxHeartbeats 3000000
variable {P B T : Type} [DecidableEq P] [DecidableEq B] [DecidableEq T]
open Consistency Composition BookSetoffIntake

open BookSemantic BookLedger BookFill.ChargeTests BookSuretyPayment BookChronology BookReadingCase

def active : File String := ⟨live.other,live.notice,actual⟩
def before (a : Input) :=
  let z := a.history
  finish z.part z.objected z.intact z.yes z.seq
def updated (a : Input) := revise (before a) active
def terms : Terms := ⟨none,.prohibited⟩

theorem actual_ok (a : Input) : supported (updated a) evidence := by
  rw [← supported_exact,exact_check]
  exact ⟨⟨BookCashRaceTests.t,rfl,rfl⟩,run_actual⟩

def changedLedger (a : Input) (o : SheetFor a) (x : FinalAnswers String) :=
  let z := a.history
  solves (updated a) evidence terms x ∧ balanced (updated a) x ∧
  finalBalance (updated a) counter (workAt z.part z.objected z.intact z.yes z.seq o)
    (tillAt z.part z.objected z.intact z.yes z.seq o) x ∧
  (∀ i, i ≠ .posting → i ≠ .bar → i ≠ .assigned →
     endAt z.part z.objected z.intact z.yes z.seq o i = finalView (before a) i (x i)) ∧
  (x .posting).applied (updated a).notice.id = 150 ∧ x .assigned = ((150,550) : Nat × Nat)

theorem transfer105 (a : Input) (d : Int) (o : SheetFor a) (h : BookLedger.result a d o) :
    ∃ x, changedLedger a o x := by
  obtain ⟨_,_,_,_,old,sol,_,bal,eq⟩ := BookLedger.every _ _ _ _ _ _ _ _ _
    ((posted_iff ..).mp (h.2.1 []))
  have ok := transferred (before a) active evidence terms old sol (actual_ok a)
  have law := balance _ _ _ _ ok
  have same : active.result.retained = (before a).assignment.retained := totals.1.trans rfl
  refine ⟨patch old active,ok,law,balanced_after (before a) active old _ _ _ bal same,?_,
    law.1.trans totals.2.2.1,Prod.ext totals.2.2.1 totals.2.2.2⟩
  intro i p b u
  exact (congrFun eq i).trans (congrArg (finalView (before a) i) (preserve active old i p b u).symm)

def extended := { BookLedger.system with
  possible := fun a r => BookLedger.system.possible a r ∧
    let z := a.history
    ∃ o x, BookLedger.result a r.1.delta o ∧
      workAt z.part z.objected z.intact z.yes z.seq o = r.2 ∧
      bankAt o .bank = r.1.delta ∧ bankAt o .principal = (r.1.share 420 : Int) ∧
      changedLedger a o x }

theorem witness105 (a : Input) (u : Allocation × Work) :
    Witness extended a u ↔ Witness BookLedger.system a u := by
  constructor
  · exact fun h => ⟨h.1.1,h.2⟩
  rintro h
  obtain ⟨o,single,w,b,p,_⟩ := h.1.2
  have res : BookLedger.result a u.1.delta o := ⟨⟨u.1,u.2,h,rfl⟩,single⟩
  obtain ⟨x,proof⟩ := transfer105 _ _ _ res
  exact ⟨⟨h.1,o,x,res,w,b,p,proof⟩,h.2⟩

theorem joint105 : JointlyRealizable extended := by
  intro a ha
  obtain ⟨u,h⟩ := BookLedger.joint105 a ha
  exact ⟨u,(witness105 a u).mpr h⟩

theorem compatible105 : Compatible extended := joint_implies_compatible _ joint105

theorem any_file105 (a : Input) (d : Int) (o : SheetFor a) (h : BookLedger.result a d o)
    (file : File String) (docs : Evidence String T) :
    let z := a.history
    let f := revise (before a) file
    (∃ x, solves f docs terms x ∧ balanced f x ∧
      finalBalance f counter (workAt z.part z.objected z.intact z.yes z.seq o)
        (tillAt z.part z.objected z.intact z.yes z.seq o) x ∧
      ∀ i, i ≠ .posting → i ≠ .bar → i ≠ .assigned →
        endAt z.part z.objected z.intact z.yes z.seq o i = finalView (before a) i (x i)) ↔
    inspect f docs = none ∧ file.result.retained = (before a).assignment.retained := by
  obtain ⟨_,_,_,_,old,sol,_,bal,eq⟩ := BookLedger.every _ _ _ _ _ _ _ _ _
    ((posted_iff ..).mp (h.2.1 []))
  dsimp only
  rw [supported_exact]
  constructor
  · rintro ⟨x,hx,_,cash,_⟩
    exact ⟨(execution_exact ..).mp hx.1,cash.2.2.2.2.1.trans bal.2.2.2.2.1.symm⟩
  rintro ⟨sup,same⟩
  have ok := transferred (before a) file docs terms old sol sup
  refine ⟨patch old file,ok,balance _ _ _ _ ok,
    balanced_after (before a) file old _ _ _ bal same,?_⟩
  intro i p b u
  exact (congrFun eq i).trans (congrArg (finalView (before a) i) (preserve file old i p b u).symm)

open BookUnified
theorem list_exact (a : Input) (ha : BookSemantic.model.admissible a) (d : Int) :
    d ∈ solutions a.history.rows ↔
      ∃ o x, BookLedger.result a d o ∧ changedLedger a o x := by
  rw [BookLedger.list_exact a ha d]
  constructor
  · rintro ⟨o,h⟩
    obtain ⟨x,p⟩ := transfer105 _ _ _ h
    exact ⟨o,x,h,p⟩
  rintro ⟨o,_,h,_⟩
  exact ⟨o,h⟩

end Obligations.Audit.BookPositive
