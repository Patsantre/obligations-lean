import Audit.BookSalesTests
namespace Obligations.Audit.BookFill.ChargeTests
open BookSanctionTests BookReadings Events Origin Identity BookChronology Consistency Composition
set_option maxRecDepth 8192
set_option maxHeartbeats 3500000

variable (delta : Observed) (f : Policy String)
variable (t : BookSanctions.Terms String String)
  (kind : t = pending ∨ t = tiny ∨ t = policy) (ok : BookSanctions.valid (ctx t))
local notation "T" => scenarios t delta kind ok
local notation "Ds" => books (applyPolicy T f)

noncomputable def lotsAt (i : Bool) : Sales.Batch ((Ds) i) notices := match i with
  | false => by
    refine ⟨cappedOut,[lotA],both,5,4,limited_run.1,correct_notices.2.1,rfl,?_,?_,rfl,by rfl⟩
    · intro x mem
      simp at mem
      subst x
      rfl
    intro x mem
    simp at mem
    subst x
    decide
  | true => by
    refine ⟨cappedOut,[lotA,lotB],both,5,4,limited_run.1,correct_notices.2.2.1,rfl,?_,?_,rfl,by rfl⟩
    · intro x mem
      simp at mem
      rcases mem with rfl | rfl <;> rfl
    intro x mem
    simp at mem
    rcases mem with rfl | rfl <;> decide

theorem two_dates105 :
    let expanded := Sales.detailed notices Ds (lotsAt delta f t kind ok)
    JointlyRealizable (simultaneous105 expanded (links expanded) (historiesFrom expanded)
      (ties (applyPolicy T f))) :=
  Sales.sales105 T f notices (lotsAt delta f t kind ok)

private theorem within (d : Identity.Case String String sarbash)
    (lo : (planOf d).low intervening .surviving = 0)
    (hi : (planOf d).high intervening .surviving = 300) (n : Nat) :
    (∃ y, Witness (planOf d).model ((planOf d).view intervening) y ∧
      (planOf d).ledger y .surviving = some n) ↔ n ≤ 300 := by
  let p := planOf d
  constructor
  · rintro ⟨y,w,hit⟩
    obtain ⟨m,eq,_,le⟩ := (p.projection intervening _).mp ⟨y,w,rfl⟩ .surviving
    rw [Option.some.inj (hit.symm.trans eq),← hi]
    exact le
  intro le
  let pick : BookSuretyPayment.Key → Nat := fun k => match k with
    | .surviving => n
    | _ => p.low intervening k
  have fit (k) : p.low intervening k ≤ pick k ∧ pick k ≤ p.high intervening k := by
    cases k <;> try exact ⟨Nat.le_refl _,limits d intervening _⟩
    change (planOf d).low intervening .surviving ≤ n ∧ n ≤ (planOf d).high intervening .surviving
    rw [lo,hi]
    exact ⟨Nat.zero_le _,le⟩
  obtain ⟨y,w,values⟩ := (p.projection intervening (fun k => some (pick k))).mpr
    (fun k => ⟨_,rfl,fit k⟩)
  exact ⟨y,w,congrFun values .surviving⟩

theorem intervening105 (n : Nat) :
    let d := Sales.build (lotsAt delta f t kind ok true)
    (∃ y, Witness (planOf d).model ((planOf d).view intervening) y ∧
      (planOf d).ledger y .surviving = some n) ↔ n ≤ 300 := by
  exact within (Sales.build (lotsAt delta f t kind ok true)) filing_difference.2.2.2.1 filing_difference.2.2.2.2.1 n

end Obligations.Audit.BookFill.ChargeTests
