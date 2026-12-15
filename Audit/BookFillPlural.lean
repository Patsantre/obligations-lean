import Audit.BookFillPathJoint
import Audit.BookClaimants
namespace Obligations.Audit.BookFill
open Consistency Composition Paragraphs ParagraphSources RegistryIdentity BookReadings
open Surety (Moment)
open BookCoDebtors BookLodging PluralObligation
variable {P : Type} [DecidableEq P] {price : BookDeposit.Ledger P}

structure GroupFile {P : Type} [DecidableEq P] (price : BookDeposit.Ledger P) where
  n : Nat
  m : Nat
  group : Extension price (BookDeposit.totals price) n
  pool : Pool group m
  venue : Deposit.Venue
  order : Instruction venue
  receipt : Cash venue price.cut.day
  lodged : BookLodging.ready pool order receipt
  facts : P → SeveralDebtors.ClaimFacts
  affected : Fin n
  event : SeveralDebtors.PersonalEvent
  factsAgree : ∀ i, group.facts i = SeveralDebtors.record facts (group.parties.member affected)
    event (group.parties.member i)
  samePayer : group.payer = group.buyer
  paid : receipt.credited order.asOf = BookCoDebtors.remaining group

inductive GroupKey where | personal | shares | joint | recourse | competing | deposit
  deriving DecidableEq

def groupRoot : GroupKey → Paragraph
  | .personal => ⟨.notion,0⟩
  | .shares => ⟨.performance,17⟩
  | .joint => ⟨.performance,18⟩
  | .recourse => ⟨.performance,21⟩
  | .competing => ⟨.performance,22⟩
  | .deposit => ⟨.performance,23⟩

variable (w : GroupFile price)

def groupBlock : Block GroupKey where
  root := groupRoot
  distinct := by intro i j h; cases i <;> cases j <;> first | rfl | cases h
  need := by intro i; apply (bankRemaining_exact _).mp; cases i <;> rfl
  primary := by intro i; have h := leader_root (groupRoot i); cases i <;> exact h
  unrestricted := by intro i; cases i <;> rfl
  args
    | .personal => ⟨P,Nat,inferInstance,PUnit.unit⟩
    | .shares => ⟨w.n,PUnit.unit⟩
    | .joint => ⟨w.n,PUnit.unit⟩
    | .recourse => ⟨P,w.n,(BookDeposit.totals price).due,PUnit.unit⟩
    | .competing => ⟨P,inferInstance,w.m,BookCoDebtors.remaining w.group,PUnit.unit⟩
    | .deposit => ⟨P,Unit,w.venue,price.cut.day,PUnit.unit⟩

/-- В этом блоке проверяется требование продавца к членам группы.
Факты за пределами группы не дают основания предъявить его иному лицу. -/
def memberFacts (person : P) : SeveralDebtors.ClaimFacts :=
  { w.facts person with valid := (∃ i, w.group.parties.member i = person) ∧ (w.facts person).valid }

theorem memberFacts_eq (i : Fin w.n) :
    memberFacts w (w.group.parties.member i) = w.facts (w.group.parties.member i) := by
  simp [memberFacts,show ∃ j, w.group.parties.member j = w.group.parties.member i from ⟨i,rfl⟩]

theorem member_record (i : Fin w.n) :
    SeveralDebtors.record (memberFacts w) (w.group.parties.member w.affected)
      w.event (w.group.parties.member i) = w.group.facts i := by
  rw [w.factsAgree i]
  simp only [SeveralDebtors.record, memberFacts_eq]

def personalData : PersonalDefenceConsistency.History P Nat :=
  ⟨price.seller,fun _ => .perform (BookCoDebtors.remaining w.group),memberFacts w,w.group.parties.member w.affected,w.event⟩

def sharesOnly : Extension price (BookDeposit.totals price) w.n :=
  {w.group with grounds := {}}

def finalMoment : Moment := ⟨w.order.asOf,(atStep price 3).withinDay + 1⟩

def recovery : RecourseConsistency.History P w.n (BookDeposit.totals price).due :=
  { (internal w.group).history with paymentDay := finalMoment w }

def groupMoment : GroupKey → Moment
  | .competing => atStep price 3
  | .deposit | .recourse => finalMoment w
  | _ => atStep price 2

def groupSource : (groupBlock w).Source where
  cut := groupMoment w
  known := groupMoment w
  facts
    | .personal => personalData w
    | .shares => (divided (sharesOnly w)).history
    | .joint => (solidAt w.group 2).history
    | .recourse => recovery w
    | .competing => (direct w.pool).history
    | .deposit => (BookLodging.price w.pool w.order w.receipt w.pool.seller w.lodged).history

end Obligations.Audit.BookFill
