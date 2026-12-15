import Audit.BookCashRaceJoint
import Audit.AssumedForeignSetoff
import Audit.AssumedActConsistency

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

structure Shift (K P : Type) where
  id : K
  incoming : P
  business : Business
  signers : Signers
  signed : Moment
  consent : Option Moment
  notBefore : Option Moment
  cut : Moment
  known : Moment
  journal : List (ClaimTransfer.Entry K (DebtAssumption.Posting K P Unit))
  counter : K
  amount : Nat
  act : K
  content : Content K
  due : Moment
  performed : Option Moment
  excluded : List (Exclusion K)

variable (out : Totals) (u : Shift K P)

def contractId := (s.contract p.tender.contract).id

def agreement : Agreement K P :=
  ⟨⟨contractId p,contractId p,u.id,u.id,c.buyer,s.buyer,u.incoming⟩,
    u.signers,u.business,.ordinary,u.notBefore⟩

def facts : DebtAssumption.Facts K P :=
  let v := agreement p c u
  {completeThrough := u.known,assents := v.simultaneous u.signed,
   messages := (u.consent.map v.directConsent).toList}

def source : Source K P Unit :=
  let right := portion g p a r c
  {contract := right.contract,claim := {right.claim with creditor := c.buyer,quantity := out.due},
   exercise := right.exercise,time := r.through,includeOpening := false,through := u.cut}

def file : DebtAssumption.File K P Unit :=
  ⟨source g p a r c out u,agreement p c u,facts p c u,u.journal,none,[],fun _ => none⟩

def debtCase : Assessment (DebtAssumptionConsistency.History K P) Unit :=
  ⟨⟨agreement p c u,facts p c u,u.signed,u.consent,none⟩,u.cut,u.known,()⟩

def counter : Claim K P Unit := ⟨u.counter,c.buyer,s.buyer,(),u.amount,true,.ordinary⟩

def side : SideDuty K P K :=
  ⟨contractId p,contractId p,u.act,⟨s.buyer,c.buyer,u.content⟩,u.due,u.performed⟩

def rights : Rights K P := ⟨(agreement p c u).ref,u.excluded⟩

def runShift := (file g p a r c out u).atTime u.cut u.known

def reserved := (x.rows.map ClaimTransfer.Entry.id) ++
  (g.wires.rows.map WireBook.Entry.id) ++ [p.receiptId]

def orderly :=
  0 < out.due ∧ u.signed.before r.through = false ∧ u.known.before u.cut = false ∧
  s.buyer ≠ c.buyer ∧ s.buyer ≠ u.incoming ∧ c.buyer ≠ u.incoming ∧
  u.consent.all (fun t => !t.before u.signed) = true ∧
  u.journal.all (fun v => v.right == contractId p && r.through.before v.time &&
    !u.cut.before v.time && !(reserved g p x).contains v.id) = true ∧
  x.rows.all (fun v => !r.through.before v.time) = true

instance orderlyDecidable : Decidable (orderly g p r c x out u) := by
  unfold orderly
  infer_instance

theorem admissible_shift (ok : orderly g p r c x out u) :
    (DebtAssumptionConsistency.model K P).admissible (debtCase p c u) := by
  obtain ⟨_,_,known,orig,diff,inc,consent,_⟩ := ok
  have self : u.known.before u.known = false := by simp [Moment.before]
  refine ⟨known,self,orig,diff,inc,rfl,rfl,rfl,?_,rfl,rfl⟩
  intro t eq
  change u.consent = some t at eq
  simpa [eq,Option.all] using consent

variable (b : Running K P out.due) (v : Decision)

theorem shift_read (ok : orderly g p r c x out u)
    (read : runShift g p a r c out u = .ok (b,v)) :
    Witness (DebtAssumptionConsistency.model K P) (debtCase p c u) v ∧
    AssumedCreditJournal.accounted b := by
  obtain ⟨d,w⟩ := DebtAssumptionConsistency.transfer_realizable _ (admissible_shift g p r c x out u ok)
  have eq := AssumedForeignSetoff.decision_at_cut (file g p a r c out u) u.cut u.known b v read
  have same : v = d := Except.ok.inj (eq.symm.trans (w.2 () () (.decision _) rfl))
  subst d
  exact ⟨w,AssumedCreditJournal.atTime_accounted (file g p a r c out u) u.cut u.known b v read⟩

end Obligations.Audit.BookCash
