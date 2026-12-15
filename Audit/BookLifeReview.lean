import Audit.BookLifePairs
namespace Obligations.Audit.BookLife
open Surety Surety.Change Surety.Deadline Surety.Lifecycle
open BookFill.ChargeTests BookDiagnosis.Positive BookSanctionTests
open PersonalLiquidationConsistency (Sequence)
set_option maxRecDepth 8192
set_option maxHeartbeats 5000000

theorem input (f : Facts) (ys : History) :
    ∃ l, file f ys = .ok l ∧ l.key = issued.file.loan.id ∧ l.terms = issued.file.terms ∧
      l.tranches = [tranche f] ∧ l.succession = f.succession ∧ l.duration = f.duration ∧
      l.refusals = f.refusals ∧ l.filings = ys.map entry ∧
      l.ledger.map (fun p => (p.receipt.day,p.receipt.amount,p.receipt.under)) =
        [(5,300,none),(1,100,none),(2,1000,some "поручительство")] := by
  exact ⟨_,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩

theorem revisions (a : Amendment) (day : Nat) (eff : a.effectiveOn ≤ day)
    (no : BookDischarge.approved (tranche {}).initial a day day = false)
    (full : a.cappedIncreases = none) :
    let t := tranche {amendment := some a}
    reading t.initial t.change day day = ⟨a.revised,t.initial⟩ :=
  BookDischarge.fallback _ a day day eff no full

theorem succession (t : Change.Transfer String) (d : Nat) :
    ((Succession.debtTransfer t).atDay issued.file.loan.debtor d).standing = .ended ↔
      BookDischarge.endAt t d :=
  BookDischarge.ended_iff ..

theorem refusalLater (r : Refusal String) (f : Facts) (d k : Nat)
    (h : r.ends (f.succession.atDay issued.file.loan.debtor r.offeredOn).debtor
      issued.file.loan.creditor issued.file.terms.surety 1 d = true) (le : d ≤ k) :
    r.ends (f.succession.atDay issued.file.loan.debtor r.offeredOn).debtor
      issued.file.loan.creditor issued.file.terms.surety 1 k = true :=
  BookDischarge.refusal_persists _ _ _ _ _ _ _ h le

theorem deadline (f : Facts) (day : Nat) (acc : Option Acceleration) :
    (tranche {f with acceleration := acc}).windowAt normalize.calendar firstDate .absent day =
    (tranche f).windowAt normalize.calendar firstDate .untilActualPayment day :=
  BookDischarge.maturity (tranche f) _ _ _ acc

theorem afterExpiry :
    result {duration := .fixed ⟨1,1,2,by decide⟩, amendment := some (change 2400 true)} [suit] = .error .changeAfterExpiry := rfl

variable (part objected intact yes : Bool) (seq : Sequence)
local notation "Strict" => identical policy part objected intact yes seq (some 16) none enlarged
local notation "Stages" => staged policy part objected intact yes seq (some 16) none enlarged

theorem witness :
    Strict (single early 500) ∧ Strict (single late 400) ∧ ¬ Strict conflict ∧ Stages conflict :=
  minimal105 part objected intact yes seq policy (some 16) none
    ((BookGround.cases105 part objected intact yes seq (some 16) none).1.mpr ⟨rfl,True.intro⟩)

def known (f : Facts) (qs : List Ask) :=
  qs.all fun q => (cap (result f q.1)).isSome

inductive Finding where
  | baseFailure | incomplete | rejected | stagedOnly | both
  deriving DecidableEq

def review (m : Variant) (x : Option Nat) (gap : Option Int) (f : Facts) (qs : List Ask) :=
  if !(offsetOK m x && bankOK gap) then Finding.baseFailure
  else if !known f qs then .incomplete
  else if !check m x gap f qs then .rejected
  else if strict m x gap f qs then .both
  else .stagedOnly

variable (m : Variant) (x : Option Nat) (gap : Option Int) (f : Facts) (qs : List Ask)

theorem incomplete_iff :
    review m x gap f qs = .incomplete ↔
      BookGround.audit105 (termsOf m) part objected intact yes seq x gap ∧
      ∃ q ∈ qs, cap (result f q.1) = none := by
  rw [← accept part objected intact yes seq]
  have k : known f qs = false ↔ ∃ q ∈ qs, cap (result f q.1) = none := by
    induction qs with
    | nil => simp [known]
    | cons q qs ih =>
      change ((cap (result f q.1)).isSome && known f qs) = false ↔ _
      simp only [List.mem_cons,or_and_right,exists_or,exists_eq_left,← ih]
      cases cap (result f q.1) <;> cases known f qs <;> simp
  rw [← k]
  unfold review
  cases offsetOK m x && bankOK gap <;> cases known f qs <;>
    cases check m x gap f qs <;> cases strict m x gap f qs <;> decide

theorem verdict :
    let original := BookGround.audit105 (termsOf m) part objected intact yes seq x gap
    let raw := identical (termsOf m) part objected intact yes seq x gap f (fun y n => (y,n) ∈ qs)
    let net := staged (termsOf m) part objected intact yes seq x gap f (fun y n => (y,n) ∈ qs)
    let v := review m x gap f qs
    (v = .baseFailure ↔ ¬ original) ∧
    (v = .rejected ↔ original ∧ known f qs = true ∧ ¬ net) ∧
    (v = .stagedOnly ↔ net ∧ ¬ raw) ∧
    (v = .both ↔ raw ∧ net) := by
  dsimp only
  have good : check m x gap f qs = true →
      (offsetOK m x && bankOK gap) = true ∧ known f qs = true := by
    intro h
    rw [check_iff part objected intact yes seq,staged_iff] at h
    refine ⟨(accept part objected intact yes seq ..).mpr h.1,?_⟩
    rw [known,List.all_eq_true]
    intro q mem
    rw [(h.2 q.1 q.2 mem).1]
    rfl
  rw [← accept part objected intact yes seq,← strict_iff,← check_iff]
  unfold review
  cases h : (offsetOK m x && bankOK gap) <;> cases k : known f qs <;>
    cases n : check m x gap f qs <;> cases strict m x gap f qs <;>
    first | decide | have := good n; simp [h,k] at this

end Obligations.Audit.BookLife
