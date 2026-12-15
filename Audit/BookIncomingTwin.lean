import Audit.BookAwarenessTests
import Obligations.DebtAssumption
namespace Obligations.Audit.BookIncoming
open DebtAssumption
open Surety (Moment)

def deal (b : Business) (delay : Option Moment) : Agreement Nat Nat :=
  ⟨⟨1,2,3,4,5,6,7⟩,.debtors,b,.ordinary,delay⟩

def direct (a : Agreement Nat Nat) (signed known : Moment) (stamp : Option Moment) : Facts Nat Nat :=
  {completeThrough := known,assents := a.simultaneous signed,messages := (stamp.map a.directConsent).toList}

def advance (a : Agreement Nat Nat) (signed known prior : Moment) (stamp : Option Moment) :
    Facts Nat Nat :=
  {completeThrough := known,assents := a.simultaneous signed,
   messages := (stamp.map (fun date => Message.mk a.ref .completedTransfer a.ref.incoming
      a.ref.creditor date (.received date) date)).toList,
   advance := [⟨8,a.ref.contract,a.ref.debt,a.ref.creditor,a.ref.original,none,prior,none,true⟩]}

def adjust (d : Decision) :=
  if d.finding = .noConsent then {d with finding := .awaitingNotice} else d

theorem twin (b : Business) (delay : Option Moment) (signed cut known prior : Moment)
    (stamp : Option Moment) (old : prior.before signed = true) (time : known.before cut = false)
    (after : ∀ t, stamp = some t → t.before signed = false) :
    let a := deal b delay
    let d := ordinaryOutcome .debtors b signed cut stamp delay
    a.decide (direct a signed known stamp) cut known = .ok d ∧
    a.decide (advance a signed known prior stamp) cut known = .ok (adjust d) ∧
    (adjust d).mode = d.mode ∧ (adjust d).effective = d.effective ∧
    ((adjust d) = d ↔ d.finding ≠ .noConsent) := by
  have self : known.before known = false := by simp [Moment.before]
  let a := deal b delay
  refine ⟨Agreement.ordinary_decision a _ signed cut known stamp time self (by simp [a,deal])
    (by simp [a,deal]) (by simp [a,deal]) rfl rfl rfl rfl rfl after,
    Agreement.advance_decision a _ signed cut known stamp 8 prior rfl old time self
      (by simp [a,deal]) (by simp [a,deal]) (by simp [a,deal]) rfl rfl rfl rfl rfl after,?_⟩
  generalize ordinaryOutcome .debtors b signed cut stamp delay = d
  cases d with
  | mk f _ _ _ _ => cases f <;> simp [adjust]

end Obligations.Audit.BookIncoming
