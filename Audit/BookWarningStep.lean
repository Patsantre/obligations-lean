import Audit.BookWarningDuty
import Obligations.SuretyRefund
namespace Obligations.Audit.BookWarning
open Surety
variable {K P : Type} [DecidableEq K] [DecidableEq P]

inductive Path where
  | creditorToSurety | debtorToSurety | creditorToDebtor
  deriving DecidableEq

def kind : Path → Collection
  | .creditorToSurety => .creditorToSurety
  | .debtorToSurety => .debtorToSurety
  | .creditorToDebtor => .creditorToDebtor

structure Transfer where
  day : Nat
  party : Path
  cash : Nat

structure LedgerState where
  day : Nat
  choice : Surety.Remedy
  repeated : Nat
  toSurety : Nat
  toDebtor : Nat
  deriving DecidableEq

def view (a : RefundAccount P) : LedgerState :=
  ⟨a.lastPaymentOn,a.choice,a.repeated,a.collectedBySurety,a.recoveredByDebtor⟩

def due (s : LedgerState) (p : Path) :=
  match p with
  | .creditorToSurety => if s.choice = Surety.Remedy.refundFromCreditor then s.repeated - s.toSurety else 0
  | .debtorToSurety => if s.choice = Surety.Remedy.recourseAgainstDebtor then s.repeated - s.toSurety else 0
  | .creditorToDebtor => if s.choice = Surety.Remedy.recourseAgainstDebtor then s.toSurety - s.toDebtor else 0

def update (s : LedgerState) (e : Transfer) :=
  match e.party with
  | .creditorToDebtor => {s with day := e.day, toDebtor := s.toDebtor + e.cash}
  | _ => {s with day := e.day, toSurety := s.toSurety + e.cash}

def step (s : LedgerState) (e : Transfer) : Option LedgerState :=
  if s.day ≤ e.day ∧ e.cash ≤ due s e.party then some (update s e) else none

theorem projected (a : RefundAccount P) (e : Transfer) :
    ((a.collect (kind e.party) e.day e.cash).toOption.map view) = step (view a) e := by
  rcases e with ⟨day,p,cash⟩
  let e : Transfer := ⟨day,p,cash⟩
  have h : due (view a) e.party = a.outstanding (kind e.party) := by cases e.party <;> rfl
  unfold step
  rw [h]
  by_cases d : e.day < a.lastPaymentOn
  · rw [if_neg (fun x => Nat.not_le_of_lt d x.1)]
    simp [RefundAccount.collect,d,bind,Except.bind,throw,MonadExceptOf.throw,Except.toOption]
  by_cases x : a.outstanding (kind e.party) < e.cash
  · rw [if_neg (fun h => Nat.not_le_of_lt x h.2)]
    simp [RefundAccount.collect,d,x,bind,Except.bind,throw,MonadExceptOf.throw,Except.toOption,pure,Except.pure]
  rw [if_pos ⟨Nat.le_of_not_lt d,Nat.le_of_not_lt x⟩]
  change ¬a.outstanding (kind p) < cash at x
  change ¬day < a.lastPaymentOn at d
  simp only [e,RefundAccount.collect,d,x,if_false,dif_neg,bind,Except.bind,pure,Except.pure]
  cases p <;> rfl

end Obligations.Audit.BookWarning
