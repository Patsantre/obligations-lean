import Audit.BookRepriceDay
import Audit.BookAfterCutTransfer
namespace Obligations.Audit.BookReprice
open BookLife BookFill.ChargeTests BookChronology
open BookAfterCut (Policy coherent usable total follows below)
open SuretyConsistency (FilingBounds)
set_option maxRecDepth 8192
set_option maxHeartbeats 1200000

abbrev Version := Option Edit
def fileAt : Version → Surety.PostedPayments String String
  | none => issued
  | some e => book e
def amount : Version → Nat
  | none => 500
  | some e => limit e
def details : Version → Facts
  | none => {}
  | some e => facts e

def signature (i : Version) (xs : History) :=
  (docket (fileAt i) endDate 8 (amount i) xs).history

theorem same (i : Version) : (fileAt i).file.journal = issued.file.journal := by
  cases i <;> rfl

theorem collectible (i : Version) :
    (fileAt i).file.collectiblePrincipal 8 limited.demand none limited.imputation = .ok (amount i) := by
  cases i with
  | none => rfl
  | some e => exact due (protectedFace e)

theorem maxClaim (e : Edit) :
    limit e = min 500 (e.face - 1400) := by
  unfold limit
  rw [(terms e).2]
  split <;> omega

theorem settled (e : Edit) :
    (borrower e).file.balances 8 = .ok ⟨e.face-1400,1000⟩ ∧
    (book e).file.balances 8 = .ok ⟨protectedFace e-1400,1000⟩ ∧
    1400 + (BookFill.position (borrower e) 8).balance = e.face ∧
    (borrower e).file.collectiblePrincipal 8 limited.demand none limited.imputation = .ok (limit e) := by
  have bal (n : Nat) : (atFace n).file.balances 8 = .ok ⟨n-1400,1000⟩ := by
    rw [BookFill.accounts_exact (atFace n) 8 (by rfl) (by rfl),BookFill.accounts,(balance n).1]
    rfl
  unfold borrower book
  rw [(terms e).1,(balance e.face).1,maxClaim]
  exact ⟨bal _,bal _,Nat.add_sub_of_le e.funded,due _⟩

theorem usableAt (i : Version) (xs : History) : usable (signature i xs) :=
  (BookDiagnosis.Filing.low (fileAt i) endDate 8 (amount i) xs).2

abbrev Demand := Version → History → Nat → Prop
def project (q : Demand) (k : FilingBounds) (n : Nat) :=
  ∃ i xs, q i xs n ∧ signature i xs = k

def correct (q : Demand) :=
  ∀ i xs n, q i xs n → cap (result (details i) xs) = some n

theorem shared (r : Policy) (q : Demand) :
    coherent r (project q) ↔
    ∃ f, total f ∧ follows r f ∧ ∀ i xs n, q i xs n → f (signature i xs) = n := by
  have reached (k n) (h : project q k n) : usable k := by
    obtain ⟨i,xs,_,rfl⟩ := h
    exact usableAt i xs
  rw [BookAfterCut.extend r (project q) reached]
  constructor
  · rintro ⟨f,a,b,h⟩
    exact ⟨f,a,b,fun i xs n m => h _ _ ⟨i,xs,m,rfl⟩⟩
  rintro ⟨f,a,b,h⟩
  refine ⟨f,a,b,?_⟩
  rintro _ n ⟨i,xs,m,rfl⟩
  exact h i xs n m

end Obligations.Audit.BookReprice
