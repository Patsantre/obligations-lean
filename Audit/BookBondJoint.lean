import Audit.BookBondHistory
import Audit.BookCitationExample
namespace Obligations.Audit.BookBond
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

def synchronized :=
  ∃ (o : BookLedger.SheetFor a) (x : I → FinalAnswers String),
    BookLedger.result a d o ∧ ∀ i, BookPositive.fits zs docs a o i (x i) ∧
      (x i .title = taken ∧ faithful (x i .title) ∧
      (∀ p c, ¬ active (x i .title) ⟨p,p,c⟩) ∧
      (∀ q, ¬ serves (x i .title) .security q) ∧
      serves (x i .title) .issuer ⟨"дополнительный","Д",.perform 5⟩)

theorem sync105 (h : BookCaseKey.grounded zs held keys docs a d) :
    synchronized zs docs a d := by
  obtain ⟨o,_,_,_,x,_,_,res,_,_,_,_,_,_,all⟩ := h
  refine ⟨o,x,res,?_⟩
  intro i
  have fit := (all i).2.2.1
  have eq := from_answer a (extractFile (zs i).fin) (docs i) (x i) fit.1
  exact ⟨fit,eq,by rw [eq]; exact history.1,by
    rw [eq]
    exact (distinct_iff _).mp ((representation _).mp history.1).1,
    by rw [eq]; exact history.2.2.2.2.1,by rw [eq]; exact history.2.2.2.2.2.1⟩

variable [DecidableEq K]
theorem exact105 (ha : BookSemantic.model.admissible a) (ids : List I)
    (cover : ∀ i, i ∈ ids) :
    BookCitation.check105 zs held keys docs a d notes accounts old ls past now ids = true ↔
    BookCitation.possible zs held keys docs a d notes accounts old ls past now (entries zs notes ids) ∧
      synchronized zs docs a d ∧ faithful sold ∧
      serves sold .security ⟨"старший","дополнительный",.perform 2⟩ := by
  rw [BookCitation.exact105 _ _ _ _ _ _ _ _ _ _ _ _ ha ids cover]
  constructor
  · intro ok
    have orig := ok
    obtain ⟨_,_,_,_,s⟩ := orig
    exact ⟨ok,sync105 zs held keys docs a d s.1.1.1.1,history.2.1,history.2.2.2.2.2.2.1⟩
  exact And.left

end Obligations.Audit.BookBond
