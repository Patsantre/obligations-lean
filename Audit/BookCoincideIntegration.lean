import Audit.BookCoincideJoint
namespace Obligations.Audit.BookCoincide
open BookIndemnity BookApportion BookCitation BookParties
set_option maxRecDepth 8192
set_option maxHeartbeats 2000000
set_option synthInstance.maxSize 512
open BookFill BookFill.Intake BookSetoffIntake BookPositive
open BookSemantic (Input)
variable {I K B T : Type} [DecidableEq B] [DecidableEq T]
variable (zs : I → Desk.Form String B) (held : I → Bool) (keys : I → K)
  (docs : I → Evidence String T) (a : Input) (d : Int)
variable (notes : Option I → Voucher) (accounts : Accounts)
variable (old : Book) (ls : BookApportion.Schedule) (past now : List Direction)

theorem together105 (h : BookCaseKey.grounded zs held keys docs a d)
    (payer : String) (arr : Death.Arrears String) (out : Confusion.UnionResult String)
    (xs : List (Obligation String Nat)) (ok : BookCoincide.faithful xs) :
    ∃ (o : BookLedger.SheetFor a) (x : I → FinalAnswers String),
      BookLedger.result a d o ∧ ∀ i, BookPositive.fits zs docs a o i (x i) ∧
      BookCoincide.faithful (duties (x i .title) ++ payable payer arr ++
        (disclosed out).map translate ++ xs) := by
  obtain ⟨o,x,res,fit⟩ := BookBond.sync105 _ _ _ _ _ _ h
  refine ⟨o,x,res,fun i => ⟨(fit i).1,?_⟩⟩
  exact (combined ..).mpr ⟨((BookBond.representation _).mp (fit i).2.2.1).1,ok⟩

end Obligations.Audit.BookCoincide
