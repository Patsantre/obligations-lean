import Audit.BookSourceOrdersSheet
namespace Obligations.Audit.BookSourceOrders
open SuretyConsistency (FilingBounds)
open BookDiagnosis.Positive BookChronology BookFill BookFill.ChargeTests BookSanctionTests

def sameKey (d e : FilingBounds) :=
  d.collectible == e.collectible && d.lower == e.lower && d.upper == e.upper && d.concurrent == e.concurrent

theorem keyEq (d e : FilingBounds) : sameKey d e = true ↔ d = e := by
  cases d; cases e
  simp [sameKey,and_assoc]

def lookup : BookEffective.Requests → FilingBounds → Nat
  | [],d => min d.collectible d.lower
  | (a,n)::ts,d => if sameKey d a then n else lookup ts d

theorem lookupEq (ts : BookEffective.Requests) (d : FilingBounds) :
    BookEffective.assign ts d = lookup ts d := by
  induction ts with
  | nil => rfl
  | cons u ts ih =>
    cases u
    simp only [BookEffective.assign,lookup,ih,keyEq]

def testList (ts : BookEffective.Requests) :=
  ts.all fun t => decide (BookEffective.legal t.1 t.2 ∧ lookup ts t.1 = t.2)

theorem testListEq (ts : BookEffective.Requests) : BookEffective.check ts = testList ts := by
  simp only [BookEffective.check,testList,lookupEq]

variable (x : Option Nat) (gap : Option Int) (ls : Requests (Lawsuits String String)) (m : Variant)

def assess (qs : List (Lawsuits String String × Nat)) :=
  (offsetOK m x && bankOK gap) && testList (qs.map fun u =>
    ((docket (receive cappedOut 5 partialSale) endDate 8 500 u.1).history,u.2))

theorem batchEq : batch m x gap = assess x gap m := by
  funext qs
  simp only [batch,compatible,assess,testListEq]

def checkAll := (branches ls).all fun us => present us && assess x gap m (amounts us)
def checkOne := ls.all (fun u => coveredAll u.2) && assess x gap m (entries ls)

theorem checkAllEq : each x gap ls m = checkAll x gap ls m := by
  simp only [each,checkAll,batchEq]

theorem checkOneEq : once x gap ls m = checkOne x gap ls m := by
  simp only [once,checkOne,batchEq]

end Obligations.Audit.BookSourceOrders
