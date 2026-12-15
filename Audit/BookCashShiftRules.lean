import Audit.BookCashShift

namespace Obligations.Audit.BookCash
open Consistency Composition PaymentAllocation DesignatedPayment BookWires BookRevaluation
open RecipientPayment ThirdPartyPayment
open Surety (Moment)
variable {K P I B L Q R : Type} {s : Sales K P I} [DecidableEq K] [DecidableEq B] [DecidableEq P]
variable (g : Dossier s B L) (p : Cash s Q R)
open BookRevaluation (Position)
open WireBook WireConsistency
variable (a z : Position) (days : Series)
open FundedSeries FundedSearch ThirdPartyCalendar
open ClaimTransfer.Bargain NoticeDiagnosis
open ReceiptCalendar (Demand)
variable {D : Type} [DecidableEq D] (r : Register D K P)
variable (ev : List (Attribution K P)) (qs : List (Observation P)) (ds : List Demand)
open ClaimTransfer
open ClaimTransfer.Formality
variable (c : Sale K P)
open ClaimTransfer.Priority
variable (x : Contest K P)
variable (e : Receipt K P)
open DebtAssumption
variable (out : Totals) (u : Shift K P)
variable (b : Running K P out.due) (v : Decision)

def actCase : Assessment (AssumedActConsistency.History K P Unit K) Unit :=
  ⟨⟨file g p a r c out u,b,v,rights p c u,side p c u⟩,u.cut,u.known,()⟩

def defenceCase (t : Moment) : Assessment (AssumedDefenceConsistency.History K P Unit) Unit :=
  ⟨⟨file g p a r c out u,counter (s := s) c u,b,v,t⟩,u.cut,u.known,()⟩

def inclusion := (rights p c u).includes (agreement p c u).ref (.act u.act) u.cut u.known
def act := (file g p a r c out u).incomingAct (rights p c u) (side p c u) u.cut u.known

def sideLaw :=
  Witness (AssumedActConsistency.model K P Unit K) (actCase g p a r c out u b v)
    (inclusion p c u,act g p a r c out u) ∧
  ∀ duty, act g p a r c out u = .ok (some duty) →
    duty.debtor = u.incoming ∧ duty.creditor = c.buyer ∧ duty.content = u.content

theorem side_read (read : runShift g p a r c out u = .ok (b,v)) :
    sideLaw g p a r c out u b v := by
  obtain ⟨o,w⟩ := AssumedActConsistency.act_realizable (actCase g p a r c out u b v)
    ⟨read,rfl,rfl,rfl,rfl,rfl⟩
  have inc : inclusion p c u = o.1 := w.2 () () (.included _) rfl
  have action : act g p a r c out u = o.2 := w.2 () () (.act _) rfl
  unfold sideLaw
  rw [inc,action]
  exact ⟨w,w.1.2.2⟩

def objections (t : Moment) :=
  let f := file g p a r c out u
  let claim := counter (s := s) c u
  ∃ can, Witness (AssumedDefenceConsistency.model K P Unit) (defenceCase g p a r c out u b v t)
    (can,b.account.remaining,u.amount) ∧
    (∀ obj, f.canInvoke u.incoming obj u.cut u.known = .ok (can obj)) ∧
    ∀ n effect,
      f.setoff s.buyer claim n effect u.cut u.known =
        .ok ⟨.notADebtor,b.account.remaining,u.amount⟩ ∧
      f.setoff u.incoming claim n effect u.cut u.known =
        .ok ⟨.belongsToAnother,b.account.remaining,u.amount⟩

theorem objections_read (ok : orderly g p r c x out u)
    (read : runShift g p a r c out u = .ok (b,v))
    (t : Moment) (mode : v.mode = .replacement) (time : v.effective = some t) :
    objections g p a r c out u b v t := by
  let h := defenceCase g p a r c out u b v t
  have legal : (AssumedDefenceConsistency.model K P Unit).admissible h :=
    ⟨read,mode,time,ok.2.2.2.2.1,rfl⟩
  obtain ⟨⟨can,pair⟩,w⟩ := AssumedDefenceConsistency.defence_realizable h legal
  have eq : pair = (b.account.remaining,u.amount) := w.1.2
  subst pair
  exact ⟨can,w,fun obj => w.2 (0,false) obj (.objection _) rfl,
    fun n effect => AssumedDefenceConsistency.old_claim h.history n effect _ _ legal⟩

theorem shift_paragraphs :
    Paragraphs.Specializes (DebtAssumptionConsistency.model K P)
      (Paragraphs.entry ⟨.succession,11⟩).statement ∧
    Paragraphs.Specializes (AssumedDefenceConsistency.model K P Unit)
      (Paragraphs.entry ⟨.succession,12⟩).statement ∧
    Paragraphs.Specializes (AssumedActConsistency.model K P Unit K)
      (Paragraphs.entry ⟨.succession,13⟩).statement := by
  refine ⟨?_,?_,?_⟩
  all_goals repeat first | exact .direct | apply Paragraphs.Specializes.typeArg | apply Paragraphs.Specializes.arg

end Obligations.Audit.BookCash
