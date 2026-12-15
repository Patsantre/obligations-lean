import Audit.BookDatedCertificate
namespace Obligations.Audit.BookEarlySale
open Surety BookFill BookFill.ChargeTests BookLife
open BookFill.Intake.OriginTrace.Capital
set_option maxRecDepth 8192
set_option maxHeartbeats 1200000

-- The filing model reads the prior day's due amount. The increase is not due before day 3.
def schedule (n : Nat) : PostedPayments String String :=
  let loan : Security.Installments String String :=
    {cappedOut.file.loan with
      principal := n, schedule := [⟨1,min n 2100⟩,⟨3,n-2100⟩], accountsForPrincipal := by simp; omega}
  {cappedOut with file := {cappedOut.file with loan := loan}}

def court (e : Edit) (cash : Nat) := receive (schedule (protectedFace e)) 5 (allocation e cash)
def limit (e : Edit) (cash : Nat) := min 500 (protectedFace e - 1100 - cash)

theorem pre (e : Edit) : (before e 5).file.balances 5 = .ok (pool e) := by
  rw [accounts_exact _ _ (by rfl) (by rfl),(snapshot e).2]

theorem credit (e : Edit) (cash : Nat) : exactCredit limited 1500 (allocation e cash) := by
  change 1000 - (cash - (e.face - 1100)) + min 1000 (cash - (e.face - 1100)) = 1000
  omega

theorem transfer (e : Edit) (cash : Nat) :
    ResaleOK limited (allocation e cash) provedIV 5 endDate ↔ cash < e.face - 100 := by
  have := e.funded
  constructor
  · intro h
    have eq := h.positive
    simp only [allocation] at eq
    omega
  intro h
  exact ⟨proved_ok.cash,proved_ok.fresh,by simp only [allocation]; omega,
    proved_ok.portion,proved_ok.distinct,proved_ok.external,proved_ok.separate,
    proved_ok.after,proved_ok.notified,proved_ok.prior,proved_ok.known,proved_ok.dates⟩

theorem left (e : Edit) (cash : Nat) :
    (position (court e cash) 8).due = protectedFace e - 1100 - cash := by
  have cap : protectedFace e ≤ e.face := (terms e).1 ▸
    Nat.min_le_left (view e 5).debtor.principal (view e 5).surety.principal
  unfold court
  rw [(credit_position _ _ _ _).2]
  let n := protectedFace e
  change min (n-1100) ((0+min n 2100+(n-2100))-1100) - min cash (e.face-1100) = n-1100-cash
  change n ≤ e.face at cap
  omega

theorem priorDays (e : Edit) (cash : Nat) :
    (position (court e cash) 1).due = min 2100 (protectedFace e) - 100 ∧
    (position (court e cash) 2).due = min 2100 (protectedFace e) - 1100 ∧
    (position (court e cash) 3).due = protectedFace e - 1100 := by
  let n := protectedFace e
  change min (n-100) ((0+min n 2100)-100) = min 2100 n-100 ∧
    min (n-1100) ((0+min n 2100)-1100) = min 2100 n-1100 ∧
    min (n-1100) ((0+min n 2100+(n-2100))-1100) = n-1100
  omega

def raw (e : Edit) (cash : Nat) :=
  let f := (court e cash).file
  loanDebt f.loan f.status f.calendar 8 f.journal {} limited.demand

theorem raw_eq (e : Edit) (cash : Nat) :
    raw e cash = Net.principalDebt issued.file.terms issued.file.loan.id issued.file.loan.creditor
      8 issued.file.journal limited.demand (protectedFace e - 1100 - cash) := by
  let val := fun x => Net.principalDebt issued.file.terms issued.file.loan.id issued.file.loan.creditor
    8 issued.file.journal limited.demand x
  let f := (court e cash).file
  let paid := Security.totalBy (postedInstallments f.loan f.journal).payments 8
  have defn : raw e cash = val (min (position (court e cash) 8).due
      ((position (court e cash) 7).due - (paid-paid))) := rfl
  have sev : (position (court e cash) 7).due = (position (court e cash) 8).due := rfl
  rw [defn,Nat.sub_self,sev,left,Nat.sub_zero,Nat.min_self]

theorem dueNow (e : Edit) (cash : Nat) :
    (court e cash).file.collectiblePrincipal 8 limited.demand none limited.imputation =
      .ok (limit e cash) := by
  let a := issued.file
  have h := Net.amount_principal a.terms a.loan.id a.loan.creditor 8 a.journal limited.demand
    (protectedFace e - 1100 - cash) (by rfl)
  have calculated : a.terms.amount 8 [raw e cash] a.journal = .ok (limit e cash) := by
    rw [raw_eq,limit,Nat.min_comm 500]
    exact h
  let run := fun z : Except Issue Nat => Except.bind (z.mapError EndIssue.terms)
    (fun x => Except.ok x)
  exact congrArg run calculated

open BookChronology
def raisedWithConsent : Edit := ⟨3100,true,by decide⟩
def suitOn (day : Nat) := [{suit with atTime := ⟨day,0⟩, principalClaimed := 2000}]
def bounds (e : Edit) (cash day : Nat) :=
  let t := summaryOf (court e cash) endDate 8 (suitOn day)
  (lo (limit e cash) t,hi (limit e cash) t)

theorem filingChange :
    bounds raisedWithConsent 1200 3 = (0,500) ∧
    bounds raisedWithConsent 1200 4 = (500,500) ∧
    bounds increase 1200 4 = (0,0) := ⟨rfl,rfl,rfl⟩

end Obligations.Audit.BookEarlySale
