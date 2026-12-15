import Audit.BookFindingFold
import Audit.BookClaimExposure
namespace Obligations.Audit.BookClaimCausation
open IndependentGuarantee BeneficiaryLiability
open BookClaimExposure BookClaimCause BookShareHistory
open BookSameData (Expenses bill)
open BookFilingFamily (Core)
open BookBeneficiary (assigned Point)
open BookUnified (ledger105)
open BookClaimPrecision (journal unit)
open BookClaimPortions (accepted opening)
open BookClaimScale (known scale)
open BookClaimJournal (final)
open BookEditionsTests (points)
set_option maxRecDepth 8192
set_option maxHeartbeats 6000000

def missing (s : Option Shares) (x : Nat) :=
  let ev := {BookExpenseLink.evidence s x (.attributable .unjustifiedDemand) with
    findings := [⟨⟨16,1⟩,[.unjustifiedDemand],none⟩]}
  (assess (BookBank.file ledger105 true) BookExpenseLink.recourse ev BookBankGap.actual.cut).map
    fun a => a.paymentLoss

theorem gap (s : Option Shares) (x : Nat) : missing s x = .error .causalAmount := by rfl

def distribution (f : Schedule) (n : Nat) := assigned (450-n) (f (450-n) 420)

def direct (n : Nat) (s : Shares) (x : Nat) :=
  (assess (BookBank.file ledger105 true) BookExpenseLink.recourse
    {BookExpenseLink.evidence (some s) x (.attributable .unjustifiedDemand) with
     findings := [⟨⟨16,1⟩,[.unjustifiedDemand],some n⟩]} BookBankGap.actual.cut).map
    fun a => (a.paymentLoss,a.bankCapitalCeiling,a.bankBalance,a.principalBalance)

theorem recompute (f : Schedule) (h : legal 450 f) (n x : Nat) :
    let s := distribution f n
    evaluate n (some s) x = .ok (s,some 30,s.bank,s.principal+x) := by
  have good := (h.2 (450-n) (by omega)).2.2 420 (by decide)
  have eq : allocate ⟨30,420,0⟩ (min 450 (450-n)) (some (distribution f n)) =
      .ok (distribution f n) := by
    rw [Nat.min_eq_right (by omega)]
    exact good
  dsimp only
  let finding : Finding := ⟨⟨16,1⟩,[.unjustifiedDemand],some n⟩
  have read : BookFinding.actual [finding] BookBankGap.actual.cut = .ok finding := by
    rw [BookFinding.fold]
    change BookFinding.finish [finding] (some finding) = _
    simp [BookFinding.finish,BookFinding.conflict,Finding.sameConclusion,finding]
  change direct n (distribution f n) x = _
  conv =>
    lhs
    unfold direct
    arg 2
    whnf
    pattern beneficiaryFindingAt% _ _
    change BookFinding.actual [finding] BookBankGap.actual.cut
    rw [read]
  conv =>
    lhs
    arg 2
    whnf
    pattern allocate _ _ _
    change allocate ⟨30,420,0⟩ (min 450 (450-n)) (some (distribution f n))
    rw [eq]
  rfl

theorem unchanged (f : Schedule) (h : legal 450 f) (n : Nat) :
    allocate ⟨30,420,0⟩ (450-n) (some (distribution f 400)) =
      .ok (distribution f 400) ↔ n = 400 := by
  have prev : allocate ⟨30,420,0⟩ 50 (some (distribution f 400)) =
      .ok (distribution f 400) := (h.2 50 (by decide)).2.2 420 (by decide)
  constructor
  · intro fresh
    have a := allocationConserves _ _ _ _ fresh
    have b := allocationConserves _ _ _ _ prev
    omega
  rintro rfl
  exact prev

variable (e : Expenses) (xs : List Row) (zs : List Point)
variable (d : BookClaimPortions.Case) (closed : Bool) (n v : Nat)

def add := Row.mk (450-n) 420 v v

def possible :=
  n ≤ 450 ∧ ∃ core, audited e (add n v :: xs) zs d closed core ∧
    core.schedule (450-n) 420 = v ∧
    ∀ x, evaluate n (some (assigned (450-n) v)) x =
      .ok (assigned (450-n) v,some 30,450-n-v,v+x)

theorem possible_iff :
    possible e xs zs d closed n v ↔ n ≤ 450 ∧
    BookAcrossPayments.background e (add n v :: xs) zs ∧
    accepted d ∧ known d.rows ∧ (∀ ls, journal d (unit d) ls →
      ((final (scale (unit d) (opening d)) ls).first = 0 ↔ closed = true)) := by
  rw [←BookClaimPrecision.joint105,←BookClaimExposure.joint105]
  constructor
  · rintro ⟨le,core,a,_⟩
    exact ⟨le,core,a⟩
  rintro ⟨le,core,a⟩
  obtain ⟨legal,rec,_⟩ := state _ _ _ _ a.1
  have m := rec (add n v) (by simp)
  have eq : core.schedule (450-n) 420 = v := Nat.le_antisymm m.2 m.1
  refine ⟨le,core,a,eq,?_⟩
  intro x
  have out := recompute _ legal n x
  simp only [distribution,eq,assigned] at out
  exact out

def low (n : Nat) := max (420-n) (35-(n-400))
def high (n : Nat) := min (min 420 (450-n)) (35+(400-n))

theorem interval :
    possible bill [] points paid true n v ↔ n ≤ 450 ∧ low n ≤ v ∧ v ≤ high n := by
  obtain ⟨⟨prev,_,fees⟩,ok⟩ := (BookClaimPrecision.joint105 ..).mp paid105
  rw [possible_iff]
  have bg : BookAcrossPayments.background bill [add n v] points ↔
      check 450 ([add n v] ++ entries points) = true :=
    ⟨fun a => a.2.1, fun a => ⟨prev,a,fees⟩⟩
  rw [bg,and_iff_left ok,check_iff]
  simp [valid,bounded,localOK,fitsPair,points,entries,add,low,high]
  omega

theorem samePrincipal :
    possible bill [] points paid true n 35 ↔ 385 ≤ n ∧ n ≤ 415 := by
  rw [interval]
  unfold low high
  omega

theorem attainable (le : n ≤ 450) :
    possible bill [] points paid true n (low n) ∧ possible bill [] points paid true n (high n) := by
  rw [interval,interval]
  unfold low high
  omega

theorem witness105 :
    possible bill [] points paid true 0 420 ∧ possible bill [] points paid true 400 35 ∧
    possible bill [] points paid true 385 35 ∧ ¬ possible bill [] points paid true 384 35 ∧
    (∀ s x, missing s x = .error .causalAmount) := by
  exact ⟨(attainable 0 (by decide)).1,(samePrincipal _).mpr (by decide),
    (samePrincipal _).mpr (by decide),fun h => (by decide : ¬ (385 ≤ 384 ∧ 384 ≤ 415))
      ((samePrincipal _).mp h),gap⟩

end Obligations.Audit.BookClaimCausation
