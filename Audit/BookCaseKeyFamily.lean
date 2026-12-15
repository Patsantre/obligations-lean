import Audit.BookCaseKeyRegisters
namespace Obligations.Audit.BookCaseKey
open BookFill BookFill.Intake BookReadings AssignedSetoff
open Surety (Moment)
set_option maxRecDepth 8192
set_option maxHeartbeats 3000000
variable {P B T : Type} [DecidableEq P] [DecidableEq B] [DecidableEq T]
open Consistency Composition BookSetoffIntake
open BookPositive BookSemantic BookUnified BookLedger Versions Versions.Catalog
variable {I K : Type}
open IndependentGuarantee.BeneficiaryLiability (Shares)
open BookSync (mainRow readSheet legal hearingOf lossOf effects)
variable (zs : I → Desk.Form String B) (held : I → Bool) (keys : I → K)
  (docs : I → Evidence String T) (a : Input) (d : Int)

def forms (refs : I → Ref) :=
  ∃ rs, (∀ i, BookPositive.summarize (zs i) (held i) = some (rs i)) ∧
    consistent (includeBase refs) (BookSync.extend (mainRow d) rs)

def criterion (refs : I → Ref) :=
  d ∈ solutions a.history.rows ∧
  (∀ i, timely a (zs i).fin) ∧ (∀ i, supported (zs i).fin (docs i)) ∧
  (∃ index, faithful zs keys index) ∧ forms zs held d refs

def byFacts (_ : I) := primary
def byFile (i : I) := fromForm (zs i)

theorem prior (ha : BookSemantic.model.admissible a) :
    BookSync.full zs held keys docs a d ↔ criterion zs held keys docs a d byFacts := by
  rw [← BookSync.complete105,BookSync.system_iff _ _ _ _ _ _ ha,consistent_iff]
  constructor
  · rintro ⟨⟨⟨rs,done,pairs⟩,auth,idx⟩,mem,t,agree⟩
    refine ⟨mem,t,auth,idx,rs,done,(join ..).mpr ⟨fun i j => weaken _ _ _ _ (pairs i j),?_⟩⟩
    intro i
    have p := agree i
    dsimp only at done
    rw [done i,Desk.agrees_exact] at p
    exact weaken _ _ _ _ p
  rintro ⟨mem,t,auth,idx,rs,done,ok⟩
  obtain ⟨pairs,front⟩ := (join ..).mp ok
  refine ⟨⟨⟨rs,done,fun i j => (same primary _ _).mp (pairs i j)⟩,auth,idx⟩,mem,t,?_⟩
  intro i
  rw [done i,Desk.agrees_exact]
  exact (same primary _ _).mp (front i)

theorem by_reference (h : criterion zs held keys docs a d byFacts) (refs : I → Ref) :
    criterion zs held keys docs a d refs := by
  obtain ⟨mem,t,auth,idx,rs,done,ok⟩ := h
  obtain ⟨pairs,front⟩ := (join ..).mp ok
  exact ⟨mem,t,auth,idx,rs,done,(join ..).mpr
    ⟨fun i j => weaken _ _ _ _ ((same primary _ _).mp (pairs i j)),
      fun i => weaken _ _ _ _ ((same primary _ _).mp (front i))⟩⟩

theorem local_solution (p : Packet String B) (s : Desk.Form String B) (e : Evidence String T)
    (h : validForm p s) (auth : supported s.fin e) : ∃ x, solves p.fin e p.terms x := by
  have eq : p.fin = s.fin := congrArg (fun u : Desk.Form String B => u.fin) h.1.1
  obtain ⟨_,⟨_,_,_,_,_,_,_,_,_,ready⟩,_⟩ := (usable_exact _).mp h.2.2
  rw [h.2.1] at ready
  apply (exists_iff _ _ _ ready).mpr
  rw [supported_exact,eq]
  exact auth

theorem shared (o : SheetFor a) (res : BookLedger.result a d o)
    (auth : ∀ i, supported (zs i).fin (docs i)) :
    (∃ xs : I → FinalAnswers String, ∀ i, BookPositive.fits zs docs a o i (xs i)) ↔
      ∀ i, timely a (zs i).fin := by
  constructor
  · rintro ⟨xs,all⟩ i
    obtain ⟨v,r⟩ := (any_file105 a d o res (extractFile (zs i).fin) (docs i)).mp ⟨xs i,all i⟩
    exact ⟨((exact_check ..).mp v).1,r⟩
  intro all
  have each (i : I) : ∃ x, BookPositive.fits zs docs a o i x := by
    have replayed := ((exact_check ..).mp ((supported_exact ..).mpr (auth i))).2
    exact (any_file105 a d o res (extractFile (zs i).fin) (docs i)).mpr
      ⟨(exact_check ..).mpr ⟨(all i).1,replayed⟩,(all i).2⟩
  exact ⟨fun i => (each i).choose,fun i => (each i).choose_spec⟩

end Obligations.Audit.BookCaseKey
