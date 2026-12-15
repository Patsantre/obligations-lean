import Audit.BookCoheirExamples
import Audit.BookCoheirReport
namespace Obligations.Audit.BookCoheir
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

def forecast (f : BookCoheir.File) (policy : Budget → Window) := do
  let l ← f.scan "RUB"
  return l.interval (policy l.b)

theorem controls :
    forecast (sample 150 150) unknown = .ok (some ⟨0,100⟩) ∧
    forecast (sample 20 30) unknown = .ok (some ⟨0,30⟩) ∧
    forecast (sample 20 30) capped = .ok (some ⟨30,30⟩) ∧
    forecast (sample 20 30 [] [payment "B" 10 18]) capped = .ok (some ⟨20,20⟩) ∧
    forecast (sample 20 30 [] [payment "B" 10 18]) (fun _ => fixed 95) = .ok none ∧
    forecast (sample 20 30 [] [payment "B" 10 18]) (fun _ => fixed 90) = .ok (some ⟨0,0⟩) :=
  ⟨rfl,rfl,rfl,rfl,rfl,rfl⟩

theorem joint105 (h : BookCaseKey.grounded zs held keys docs a d)
    (f : BookCoheir.File) (currency : String) (l : Ledger) (check : f.scan currency = .ok l)
    (w : Window) (n : Nat) :
    (∃ r, l.interval w = some r ∧ r.lo ≤ n ∧ n ≤ r.hi) ↔
    ∃ (z : Nat) (o : BookLedger.SheetFor a) (x : I → FinalAnswers String),
      l.further w z n ∧ BookLedger.result a d o ∧ ∀ i, BookPositive.fits zs docs a o i (x i) ∧
      BookCoincide.faithful (BookCoincide.duties (x i .title) ++
        claims (after l.b z (paid l.rows)) 0 l.b.others) := by
  rw [← interval_exact _ _ _ check]
  constructor
  · rintro ⟨z,v⟩
    obtain ⟨o,x,res,fit⟩ := BookBond.sync105 _ _ _ _ _ _ h
    refine ⟨z,o,x,v,res,fun i => ⟨(fit i).1,?_⟩⟩
    exact (BookCoincide.merge ..).mpr ⟨(BookCoincide.from_bond _).mpr ((BookBond.representation _).mp (fit i).2.2.1).1,ordinary ..⟩
  rintro ⟨z,_,_,v,_⟩
  exact ⟨z,v⟩

end Obligations.Audit.BookCoheir
