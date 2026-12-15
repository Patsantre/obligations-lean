import Audit.BookPaymentCertificate

namespace Obligations.Audit.BookPaymentTests
open Consistency BookPayments BookReadings PaymentAllocation PerformanceTerm

def contract (days : List Nat) : Contract :=
  ⟨⟨days⟩,⟨10,1,by decide⟩,⟨10,2,by decide⟩,.unsecured,.unsecured,
    fun s => ⟨False,False,fun src _ => s = .second ∧ src = .custom⟩⟩

def day : Horizon := ⟨⟨12,1⟩,⟨12,2⟩⟩
def start : Surety.Moment := ⟨10,0⟩
def opening : Amounts := ⟨100,100⟩
def first : Transfer := ⟨⟨12,0⟩,100,.absent⟩
def second : Transfer := ⟨⟨12,1⟩,70,.atPayment .first⟩
def later : Transfer := ⟨⟨12,2⟩,1,.absent⟩

def check (days : List Nat) (xs : List Transfer) :=
  (compile (contract days) day start opening xs).map fun rs =>
    let a := finish (initial opening) rs
    (rs.map (fun r => r.payment.shares),a.remaining,a.unapplied)

theorem shift :
    check [] [first,second] = .ok ([⟨100,0⟩,⟨0,0⟩],⟨0,100⟩,70) ∧
    check [11] [first,second] = .ok ([⟨50,50⟩,⟨50,0⟩],⟨0,50⟩,20) ∧
    check [11] [first,later,second] = check [11] [first,second] ∧
    check [11] [first,first] = .ok ([⟨50,50⟩,⟨50,50⟩],⟨0,0⟩,0) :=
  ⟨rfl,rfl,rfl,rfl⟩

def half : Transfer := {first with amount := 1}

theorem rejected :
    check [11] [half] = .error (.allocation ⟨12,0⟩ .fractionalUnit) ∧
    check [11] [second,first] = .error (.outOfOrder ⟨12,0⟩) ∧
    compile (contract []) {day with known := ⟨12,0⟩} start opening [] = .error .clock :=
  ⟨rfl,rfl,rfl⟩

def key (s : Side) : Discharge.Target Nat Nat :=
  ⟨0,match s with | .first => 1 | .second => 2,3,4⟩
theorem different : distinct key := ⟨by decide,rfl,rfl⟩

theorem fractional :
    ¬(PaymentHistoryConsistency.model Nat Nat).admissible
      (journal (contract [11]) day start opening [half] key 0) := by
  rw [admissible_iff _ _ _ _ _ key 0 different]
  rintro ⟨rs,h⟩
  have e := rejected.1
  unfold check at e
  rw [h] at e
  contradiction

theorem complete :
    ∃ rs, compile (contract [11]) day start opening [first,second] = .ok rs ∧
      certificate (contract [11]) day start opening [first,second] rs key 0 sarbash ∧
      (finish (initial opening) rs).remaining = ⟨0,50⟩ ∧
      (finish (initial opening) rs).unapplied = 20 := by
  cases h : compile (contract [11]) day start opening [first,second] with
  | error =>
    have e := shift.2.1
    unfold check at e
    rw [h] at e
    contradiction
  | ok rs =>
    refine ⟨rs,rfl,certified _ _ _ _ _ _ h key 0 different sarbash,?_⟩
    have e := shift.2.1
    unfold check at e
    rw [h] at e
    exact (Prod.mk.inj (Except.ok.inj e)).2 |> Prod.mk.inj

end Obligations.Audit.BookPaymentTests
