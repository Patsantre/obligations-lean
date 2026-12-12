import Audit.SanctionReconciliation
import Audit.AwardParagraphs

namespace Obligations.Audit.SanctionJournal
open Consistency Composition Damages CourtInterestSettlement InterestPaymentHistory
open InterestPaymentEvidence PaymentAllocation AwardCredits
open Surety (Moment)

def outer (v : AmountsDue) : State := ⟨⟨v.interest,v.penalty+v.damages⟩,0⟩
def inner (v : AmountsDue) : State := ⟨⟨v.penalty,v.damages⟩,0⟩
def firstSide : Destination → Side
  | .interest => .first
  | _ => .second
def secondSide : Destination → Side
  | .penalty => .first
  | _ => .second

def transfer (v : AmountsDue) (d : Destination) (n : Nat) :=
  (outer v).due.second - (step (outer v) (firstSide d) n).due.second

theorem distribute (v : AmountsDue) (d : Destination) (n : Nat) :
    let w := allocate v (d.payment n)
    step (outer v) (firstSide d) n = {outer w with extra := n-v.total} ∧
    step (inner v) (secondSide d) (transfer v d n) = inner w := by
  cases d <;> simp [allocate,Destination.payment,firstSide,secondSide,inner,transfer,outer,
    step,Amounts.total,AmountsDue.total,State.mk.injEq,Amounts.mk.injEq] <;> omega

theorem conserved (v : AmountsDue) (d : Destination) (n : Nat) :
    let w := allocate v (d.payment n)
    (v.interest-w.interest) + transfer v d n + (n-v.total) = n ∧
    (v.penalty-w.penalty) + (v.damages-w.damages) = transfer v d n := by
  intro w
  have one := (distribute v d n).1
  have two := (distribute v d n).2
  change step (outer v) (firstSide d) n = {outer w with extra := n-v.total} at one
  change step (inner v) (secondSide d) (transfer v d n) = inner w at two
  have balance (s : State) (side : Side) (x : Nat) :
      let u := step s side x
      (s.due.first-u.due.first)+(s.due.second-u.due.second)+(u.extra-s.extra) = x := by
    cases side <;> simp only [step,Amounts.total] <;> omega
  have a := balance (outer v) (firstSide d) n
  have b := balance (inner v) (secondSide d) (transfer v d n)
  rw [one] at a
  rw [two] at b
  constructor
  · unfold transfer
    rw [one]
    exact a
  · exact b

variable {K P : Type} [DecidableEq K] [DecidableEq P]
def destination : Credit K → Option Destination
  | .paidInterest395 => some .interest
  | .paidPenalty => some .penalty
  | .paidDamages => some .damages
  | _ => none

def journal (due : AmountsDue) (rows : List (Receipt K P)) := allocate due (totals rows)

theorem advance (due : AmountsDue) (row : Receipt K P) (prior : List (Receipt K P))
    (d : Destination) (ok : destination row.credit = some d) :
    journal due (row :: prior) = allocate (journal due prior) (d.payment row.amount) := by
  unfold journal
  rw [compose]
  apply congrArg (allocate due)
  cases e : row.credit <;> simp [e,destination] at ok
  all_goals subst d
  all_goals simp [totals,add,Destination.payment,DefaultInterestConsistency.credit_cons,e,Nat.add_comm]

inductive Stage where | whole | remainder

structure Line (K P : Type) where
  row : Receipt K P
  prior : List (Receipt K P)
  purpose : Destination
  stage : Stage

variable (rows : List (Receipt K P)) (l : Line K P) (due : AmountsDue)

def active := destination l.row.credit = some l.purpose ∧ ∃ pre, rows = pre ++ l.row :: l.prior

abbrev Journal (K P : Type) := List (Receipt K P) → AmountsDue

def before (j : Journal K P) : State :=
  match l.stage with
  | .whole => outer (j l.prior)
  | .remainder => inner (j l.prior)

def after (j : Journal K P) : State :=
  let v := j (l.row :: l.prior)
  match l.stage with
  | .whole => {outer v with extra := l.row.amount - (j l.prior).total}
  | .remainder => inner v

def side : Side :=
  match l.stage with
  | .whole => firstSide l.purpose
  | .remainder => secondSide l.purpose

def amount : Nat :=
  match l.stage with
  | .whole => l.row.amount
  | .remainder => transfer (journal due l.prior) l.purpose l.row.amount

def facts : PaymentConsistency.History :=
  ⟨(before l (journal due)).due,amount l due,.firstThen (side l)⟩

def shares (j : Journal K P) := AwardParagraphs.shares (before l j) (after l j)
def book (j : Journal K P) := AwardParagraphs.book (before l j) (after l j)

theorem assigned (cut known : Moment) (clock : known.before cut = false)
    (ok : active rows l) :
    Witness PaymentDischargeConsistency.combined ⟨facts l due,cut,known,()⟩
      (shares l (journal due),book l (journal due)) := by
  apply AwardParagraphs.assigned cut known (before l (journal due)) (after l (journal due))
    (side l) (amount l due)
  apply (step_exact _ _ clock ..).mpr
  have eq := distribute (journal due l.prior) l.purpose l.row.amount
  unfold after
  rw [advance _ _ _ _ ok.1]
  cases l with
  | mk row prior purpose stage =>
    cases stage
    · exact eq.1.symm
    · exact eq.2.symm

theorem single_credit (ok : active rows l) :
    let j := journal due
    let a := {l with stage := Stage.whole}
    let b := {l with stage := Stage.remainder}
    (shares a j).second = amount b due ∧
    (shares b j).total = amount b due ∧
    book b j .unapplied = 0 ∧
    (shares a j).first + (shares b j).total + book a j .unapplied = l.row.amount := by
  have c := conserved (journal due l.prior) l.purpose l.row.amount
  have e := (distribute (journal due l.prior) l.purpose l.row.amount).1
  have tr : transfer (journal due l.prior) l.purpose l.row.amount =
      (outer (journal due l.prior)).due.second - (outer (journal due (l.row :: l.prior))).due.second := by
    unfold transfer
    rw [advance _ _ _ _ ok.1,e]
  dsimp only [shares,book,after,before,amount,AwardParagraphs.shares,AwardParagraphs.book]
  refine ⟨tr.symm,?_,rfl,?_⟩
  · rw [advance _ _ _ _ ok.1]
    exact c.2
  · rw [advance _ _ _ _ ok.1]
    exact (congrArg (fun x => ((journal due l.prior).interest -
      (allocate (journal due l.prior) (l.purpose.payment l.row.amount)).interest)
      + x + (l.row.amount-(journal due l.prior).total)) c.2).trans c.1

end Obligations.Audit.SanctionJournal
