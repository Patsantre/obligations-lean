import Audit.BookCarryLedger
namespace Obligations.Audit.BookFill.ChargeTests
open BookSanctionTests BookReadings Events Origin Identity BookChronology Consistency Sales.Timed
open BookCashBankTests (L over snd2 award2 rates check2)
open PersonalLiquidationConsistency (Sequence)
set_option maxRecDepth 8192
set_option maxHeartbeats 3500000

noncomputable def initialSource (delta : Observed) :=
  applyPolicy (Sales.trials (fun _ : Unit => calculatedCase policy delta false 100 .deathFirst
    (.inr (.inr rfl)) checked)) (fun _ => some 16) ()

theorem earlyOutput (delta : Observed) :
    (initialSource delta).book.out = receive cappedOut 5 partialSale :=
  (Sales.originAt (fun _ : Unit => calculatedCase policy delta false 100 .deathFirst
    (.inr (.inr rfl)) checked) (fun _ => some 16) ()).2.1.trans
      (show Sales.Summary.grouped limited (statementAt false) = receive cappedOut 5 partialSale from rfl)

theorem earlyPenalty (delta : Observed) : (initialSource delta).penalty = some 16 := by
  let ts := Sales.trials (fun _ : Unit => calculatedCase policy delta false 100 .deathFirst
    (.inr (.inr rfl)) checked)
  exact ((ts ()).value _ (selection _ (ts ()).valid (some 16)).1).trans
    ((selection _ checked (some 16)).2
      ((BookSanctions.filed _ checked (doc := doc 16) rfl (n := 16) rfl _).mpr rfl))

variable {I : Type} (amounts : I → Observed) (same : Bool)
def afterCredit := Sales.Timed.joint (fun i => creditAfter (amounts i) same)
  (ties (fun i => initialSource (amounts i)))

theorem after_exact : afterCredit amounts same ↔ ∀ i j, amounts i = amounts j := by
  let bank : BankSource String := ⟨L over,"кандидат",rates,award2,check2,50,none,by decide,
    by intro _ h; contradiction⟩
  have main := ledger_exact (fun i => initialSource (amounts i)) (fun i => creditAfter (amounts i) same)
    limited (receive cappedOut 5 partialSale) bank (some 16) (fun i => (amounts i).val)
    (Eq.refl (books (fun i => initialSource (amounts i)))) (fun _ _ => Eq.refl (receipts same)) (fun _ => Eq.refl limited) (fun i => earlyOutput (amounts i))
    (fun _ => Eq.refl bank) (fun i => earlyPenalty (amounts i)) (fun i => Eq.refl (some (amounts i).val))
  exact main.trans ⟨fun h i j => Subtype.eq (h i j),fun h i j => congrArg Subtype.val (h i j)⟩

theorem after_conflict :
    ¬ afterCredit (fun b : Bool => if b then ⟨30,by decide⟩ else ⟨0,by decide⟩) same := by
  intro h
  have eq := congrArg Subtype.val ((after_exact ..).mp h true false)
  change (30 : Int) = 0 at eq
  contradiction

theorem after_shared (n : Observed) :
    afterCredit (fun _ : Nat => n) same := (after_exact ..).mpr (fun _ _ => rfl)

end Obligations.Audit.BookFill.ChargeTests
