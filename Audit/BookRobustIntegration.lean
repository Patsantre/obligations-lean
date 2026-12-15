import Audit.BookRobustPlan
namespace Obligations.Audit.BookRobust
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

open BookCoheir
theorem uniform105 (h : BookCaseKey.grounded zs held keys docs a d)
    (f : BookCoheir.File) (currency : String) (l : Ledger) (check : f.scan currency = .ok l)
    (w : Window) (r : Window) (report : l.interval w = some r) :
    r.lo = r.hi ↔ ∃ (y : Amounts) (o : BookLedger.SheetFor a) (x : I → FinalAnswers String),
      solve l w r.lo = some y ∧ simultaneous l w y ∧ BookLedger.result a d o ∧
      ∀ i, BookPositive.fits zs docs a o i (x i) ∧
      ∀ z, l.compatible w z →
        BookCoincide.faithful (BookCoincide.duties (x i .title) ++ demands (balance l z)) ∧
        (∀ j, covered (balance l z) j (y j)) ∧
        sum y l.b.others = (balance l z).ceiling 0 := by
  constructor
  · intro e
    obtain ⟨y,sol,c,t⟩ := (solve_exact l w check r.lo).mp
      ((common_total l w check report _).mpr (Nat.le_refl _))
    have best : simultaneous l w y := by
      refine ⟨c,fun z p u q => ?_⟩
      rw [t,e]
      exact (possible_total l w check report _).mp ⟨u,⟨z,p,q⟩,rfl⟩
    obtain ⟨o,x,res,fit⟩ := BookBond.sync105 _ _ _ _ _ _ h
    refine ⟨y,o,x,sol,best,res,fun i => ⟨(fit i).1,fun z p => ⟨?_,?_⟩⟩⟩
    · exact (BookCoincide.merge ..).mpr ⟨(BookCoincide.from_bond _).mpr
        ((BookBond.representation _).mp (fit i).2.2.1).1,BookCoheir.ordinary ..⟩
    have safe := (simultaneous_rights _ (valid_at l w check z p) y).mp
      ((sequence _ _ _ p.2 y).mpr (c.2 z p))
    obtain ⟨u,q,eq⟩ := (total_at l w check z _ p).mpr (Nat.le_refl _)
    exact ⟨safe.1,Nat.le_antisymm safe.2 (eq ▸ best.2 z p u q)⟩
  rintro ⟨y,_,_,_,best,_⟩
  exact (one_plan l w check report).mp ⟨y,best⟩

end Obligations.Audit.BookRobust
