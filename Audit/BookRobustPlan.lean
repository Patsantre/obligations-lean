import Audit.BookRobustRights
namespace Obligations.Audit.BookRobust
set_option maxRecDepth 8192
set_option maxHeartbeats 2000000
set_option synthInstance.maxSize 512
open BookCoheir BookApportion BookCoincide
open StatutoryDebt (Holder HeirFact)
open ClaimTransfer.Statutory (Evidence)
open Surety (Moment)


variable (l : Ledger) (w : Window)
variable {f : BookCoheir.File} {currency : String} (check : f.scan currency = .ok l)

def allocate (n : Nat) := (listAtRisk l w).pay n
def solve (n : Nat) : Option Amounts := do
  let r ← l.interval w
  if n ≤ r.lo then some (allocate l w n) else none

theorem construct (r : Window) (report : l.interval w = some r) (n : Nat) (le : n ≤ r.lo) :
    common l w (allocate l w n) ∧ sum (allocate l w n) l.b.others = n := by
  obtain ⟨a,_,lo,_⟩ := edges l w check report
  have h : (listAtRisk l w).valid := valid_at l w check _ a
  rw [lo] at le
  have bound : n ≤ (listAtRisk l w).ceiling 0 := le
  have eq : sum (allocate l w n) (listAtRisk l w).others = n := by
    rw [allocate,Budget.pay,filled _ _ h.1]
    exact Nat.min_eq_left (Nat.le_trans bound (Nat.min_le_right ..))
  refine ⟨(always l w check _).mpr ⟨a,(sequence _ _ _ a.2 _).mp ?_⟩,eq⟩
  change (listAtRisk l w).collects 0 _
  refine ⟨Nat.zero_le _,fun _ _ => limited ..,fun _ m => outside _ _ _ _ m,?_⟩
  rw [eq]
  exact Nat.le_trans bound (Nat.min_le_left ..)

theorem no_report : l.interval w = none ↔ ¬ active l w := by
  rw [endpoints l w check]
  simp only [Ledger.interval,high]
  split <;> simp_all

theorem solve_exact (n : Nat) : (∃ y, common l w y ∧ sum y l.b.others = n) ↔
    ∃ y, solve l w n = some y ∧ common l w y ∧ sum y l.b.others = n := by
  constructor
  · rintro ⟨x,p,e⟩
    cases v : l.interval w with
    | none => exact False.elim (((no_report l w check).mp v) p.1)
    | some r =>
      have le := (common_total l w check v n).mp ⟨x,p,e⟩
      exact ⟨_,by simp [solve,v,le],construct l w check r v n le⟩
  rintro ⟨y,_,a⟩; exact ⟨y,a⟩

def fixture := sample 20 80 [⟨"C",yes 15,some 80⟩]
def testLedger : Ledger := ⟨fixture.budget 100 [],[]⟩
theorem scanned : fixture.scan "RUB" = .ok testLedger := rfl

theorem two_limits :
    (∃ y, common testLedger (fixed 0) y ∧ y "B" = 80) ∧
    (∃ y, common testLedger (fixed 0) y ∧ y "C" = 80) ∧
    ¬ (∃ y, common testLedger (fixed 0) y ∧ y "B" = 80 ∧ y "C" = 80) := by
  have report : testLedger.interval (fixed 0) = some ⟨100,100⟩ := rfl
  have indiv := individual_common testLedger (fixed 0) scanned report
  have h := valid_at testLedger (fixed 0) scanned _ (edges _ _ scanned report).1
  refine ⟨(indiv _ _).mpr ((covered_at _ h _ _).mpr (.inr ⟨.head _,Nat.le_refl _⟩)),
    (indiv _ _).mpr ((covered_at _ h _ _).mpr (.inr ⟨.tail _ (.head _),Nat.le_refl _⟩)),?_⟩
  rintro ⟨y,c,b,d⟩
  have le := ((common_rights _ _ scanned report y).mp c).2
  change y "B" + (y "C" + 0) ≤ 100 at le
  omega

end Obligations.Audit.BookRobust
