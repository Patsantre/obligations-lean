import Audit.BalanceSelectionOwner
import Audit.BalanceLinkTests

namespace Obligations.Audit.BalanceSelectionTests
open Consistency Composition BalanceLinks BalanceSelection BalanceLinkTests
open SettlementPaths (Date)
open Surety (Moment)
set_option maxHeartbeats 3000000
set_option maxRecDepth 8192

def date : Date := endAt ⟨9,0⟩
def stamp (_ : Unit) : Moment := date.cut
def target (k : Bool) : Address Unit := ⟨(),date.cut,if k then .closing else .opening⟩
def opening (_ : Unit) := some 50
def casesAt := GuaranteeBalances.records account

/-- Две формы выписки из одного ответа. В сокращённой форме видна
только одна из двух сумм. -/
def report (both : Bool) (x : Nat × Nat) (k : Bool) : Option (Option Nat) :=
  if x.1 = 60 then
    if k then (if both then some (some (x.2 - BalanceHistory.cash book () date.cut)) else none) else some (some (x.1 - 10))
  else if k then some (some (x.2 - BalanceHistory.cash book () date.cut)) else none

def app (both : Bool) (_ : Unit) : App Unit Bool :=
  ⟨⟨.security,21⟩,PUnit.unit,fun _ => True,
    fun b => ⟨account (),
      b.cut,b.knownThrough,()⟩,report both⟩

variable (both : Bool)

instance active (j : Unit) :
    Decidable ((RegistryArchive.dated (app both) stamp j).applies (projection book date)) :=
  isTrue ⟨rfl,trivial⟩

def evidence (j : Unit) :
    RegistrySearch.Evidence (RegistryArchive.dated (app both) stamp j) (projection book date) := by
  intro _ fixedHere
  have v : LocalVariants.fixed ⟨.security,21⟩ = false := rfl
  exact False.elim (Bool.noConfusion (v.symm.trans fixedHere))

theorem ready : RegistryArchive.Ready (app both) stamp (projection book date) := by
  intro j _ _
  refine ⟨trivial,?_⟩
  intro x y _ _ eq
  change x = y at eq
  rw [eq]

def test := BalanceSelection.check [] book casesAt opening (app both) stamp target date
  [()] [()] [false,true] (evidence both)

def combined := BalanceLinks.model [] book casesAt opening (app both) stamp target

theorem correct : test both = true ↔ (combined both).admissible date ∧
    ∃ out, Witness (combined both) date out :=
  BalanceSelection.check_iff _ _ _ _ _ _ _ _ _ _ _ _
    (by intro i; cases i; decide) (by intro j; cases j; decide)
    (by intro k; cases k <;> decide) (ready both)

theorem variableFields : ¬ ∃ mask, Footprint (app both) mask := by
  rintro ⟨m,h⟩
  have eq := (h () (60,50) false).trans (h () (100,90) false).symm
  contradiction

theorem separate : ∀ k, ∃ row ∈ options book (app false) stamp date (evidence false) (),
    row k = some (table book opening target k) := by
  intro k
  cases k with
  | false => exact ⟨report false (60,50),.head _,rfl⟩
  | true => exact ⟨report false (100,90),.tail _ (.head _),rfl⟩

theorem result : test false = false ∧ test true = true := ⟨rfl,rfl⟩

theorem impossible : ¬ ∃ out, Witness (combined false) date out := by
  intro w
  have ok := ((correct true).mp result.2).1
  have valid : (combined false).admissible date := ⟨ok.1,ok.2.1,ready false⟩
  have hit := (correct false).mpr ⟨valid,w⟩
  rw [result.1] at hit
  contradiction

theorem possible : ∃ out, Witness (combined true) date out :=
  ((correct true).mp result.2).2

def single := fast [] book casesAt opening (app both) stamp target date
  [()] [()] [false,true] (evidence both) (fun _ => ())

theorem singleChecks :
    verifyOwner book (app false) stamp date [()] [false,true] (evidence false) (fun _ => ()) = true ∧
    single false = false ∧ single true = true := ⟨rfl,rfl,rfl⟩

open GuaranteeBalances

def guessed (wrong : Bool) (k : Key Unit Bool) :=
  if wrong then ((),false) else k.1

def owners (wrong : Bool) :=
  let apps := uses account (fun _ => false)
  let inputs := seed book account (fun _ => false) day finalDate
  (verifyOwner book apps (dates day) finalDate ids keys inputs (guessed wrong),
   fast [] book casesAt opening apps (dates day) (addr day) finalDate
     [()] ids keys inputs (guessed wrong))

theorem fallback :
    owners false = (true,true) ∧ owners true = (false,true) := ⟨rfl,rfl⟩

end Obligations.Audit.BalanceSelectionTests
