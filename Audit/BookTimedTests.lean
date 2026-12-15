import Audit.BookTimedArchive
namespace Obligations.Audit.BookFill.ChargeTests
open BookSanctionTests BookReadings Events Origin Identity BookChronology Consistency Sales.Timed
set_option maxRecDepth 8192
set_option maxHeartbeats 3500000

def followUp (same : Bool) : Sales.Lot :=
  {lotB with proceeds := 900, sold := if same then provedIV.effective else lotB.sold}

def receipts (same : Bool) := [statement 8 lotA,statement 8 (followUp same)]
def reportAt (same : Bool) : Sales.Summary String String :=
  ⟨cappedOut,lotA,[followUp same],0⟩

theorem read_receipts (same : Bool) :
    Sales.calculate limited (receipts same) endDate 8 4 = some (reportAt same) := by
  cases same <;> rfl

variable (delta : Observed)
noncomputable def initialCase :=
  Sales.bookAt (fun _ : Unit => calculatedCase policy delta false 100 .deathFirst
    (.inr (.inr rfl)) checked) (fun _ => some 16) ()

theorem early_part (same : Bool) :
    portionAt both (reportAt same).lots provedIV (fun _ => false) = partialSale := by
  cases same <;> rfl

noncomputable def creditAfter (same : Bool) : Record String String := by
  have eq : portionAt (Sales.Summary.pool (initialCase delta).p (reportAt same))
      (reportAt same).lots provedIV (fun _ => false) = partialSale := early_part same
  refine
  ⟨initialCase delta,receipts same,4,reportAt same,provedIV,enteredIV,fun _ => false,
   read_receipts same,?_,?_,?_⟩
  · rw [eq]; rfl
  · rw [eq]; exact resaleMinor
  rw [eq]; rfl

noncomputable def beforeCase := (sourced true true true true .deathFirst delta).book

def makeBefore (d : Identity.Case String String sarbash)
    (p : d.p = limited) (k : d.cut = endDate) (t : d.day = 8)
    (out : d.out = receive cappedOut 5 splitSale) : Record String String := by
  refine ⟨d,receipts true,4,reportAt true,provedIV,enteredIV,fun _ => true,?_,?_,?_,?_⟩
  · rw [p,k,t]; exact read_receipts true
  · rw [p,out]; rfl
  · rw [p,k]; exact proved_ok
  rw [p,k]; exact matching.2

noncomputable def creditBefore := makeBefore (beforeCase delta) rfl rfl rfl rfl

theorem three_plans :
    (∀ same, Sales.Timed.joint (fun _ : Unit => creditAfter delta same) (fun _ _ _ => True)) ∧
    Sales.Timed.joint (fun _ : Unit => creditBefore delta) (fun _ _ _ => True) :=
  ⟨fun same => single105 (creditAfter delta same),single105 (creditBefore delta)⟩

theorem distinct_documents :
    (updated (creditAfter delta true)).out = (updated (creditBefore delta)).out ∧
    (updated (creditAfter delta false)).amount = 0 ∧
    (initialCase delta).amount = 500 ∧
    (result both (reportAt true).lots provedIV (fun _ => false)).retainedLeft = 400 ∧
    (result both (reportAt true).lots provedIV (fun _ => true)).retainedLeft = 200 :=
  ⟨Eq.trans (b := Sales.Summary.posted limited (reportAt true)) rfl rfl,rfl,rfl,rfl,rfl⟩

theorem sensitive (same : Bool) :
    (∀ u v, result both (reportAt same).lots provedIV u =
      result both (reportAt same).lots provedIV v) ↔ same = false := by
  rw [Sales.Timed.independent]
  cases same
  · exact iff_of_true rfl rfl
  exact iff_of_false (fun h => (show (400 : Nat) ≠ 200 by decide)
    (congrArg (·.retainedLeft) h)) (by decide)

end Obligations.Audit.BookFill.ChargeTests
