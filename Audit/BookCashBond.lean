import Audit.BookCashSolver
import Audit.SecurityConsistency
import Audit.SuretyConsistency
import Obligations.AssumedSecurity

namespace Obligations.Audit.BookCash
open Consistency Composition PaymentAllocation DesignatedPayment BookWires BookRevaluation
open RecipientPayment ThirdPartyPayment
open Surety (Moment)
variable {P I B L Q R : Type} {s : Sales String P I} [DecidableEq B] [DecidableEq P]
variable (g : Dossier s B L) (p : Cash s Q R)
open BookRevaluation (Position)
open WireBook WireConsistency
variable (a z : Position) (days : Series)
open FundedSeries FundedSearch ThirdPartyCalendar
open ClaimTransfer.Bargain NoticeDiagnosis
open ReceiptCalendar (Demand)
variable {D : Type} [DecidableEq D] (r : Register D String P)
variable (ev : List (Attribution String P)) (qs : List (Observation P)) (ds : List Demand)
open ClaimTransfer
open ClaimTransfer.Formality
variable (c : Sale String P)
open ClaimTransfer.Priority
variable (x : Contest String P)
variable (e : Receipt String P)
open DebtAssumption
open AssignedSetoff (Reading)
variable (out : Totals) (u : Shift String P)
variable (choice : Option Nat) (breach : Bool) (effect : Effect) (risk : Risk String P)
variable (m : Offset P) (mode : AssignedSetoff.Reading) (o : AssignedSetoff.Result P)
variable (b : Running String P o.holderRemaining) (v : Decision) (h : Estate String P)

variable (y : Proposal P)

/-- Отдельное обеспечение основной суммы у приобретателя доли. -/
structure Bond (P : Type) where
  id : String
  provider : P
  ceiling : Nat
  priorPaid : Nat
  notice : Option PerformanceTerm.Window
  permissions : List (Permission String P)
  limitation : Surety.Limitation := .notExpired
  route : Surety.Route := .solidary
  demand : Surety.DemandFacts := {}

variable (k : Bond P)

def instrument : SecurityFile String P :=
  {ref := (agreement p c u).ref,id := k.id,provider := k.provider,asset := none,
   instrument := ⟨contractId p,.surety,true,none,false,true⟩,
   validFrom := r.through,permissions := k.permissions,suretyNotice := k.notice}

def undertaking : Surety.Terms String P :=
  {id := k.id,debtor := s.buyer,creditor := c.buyer,surety := k.provider,
   formation := .writtenAgreement,scope := .specified (contractId p),effectiveFrom := r.through.day,
   totalPaymentLimit := some k.ceiling,route := k.route}

def bondHearing : Surety.Hearing String P :=
  {secured := contractId p,personalLimitation := k.limitation}

def shiftedFile := file g p a r c (afterOffset y.totals y.posting) u

def protection := (shiftedFile g p a r c u y).securityAt (instrument p r c u k) u.cut u.known

def lawsuit := (shiftedFile g p a r c u y).thirdSurety (instrument p r c u k)
  (undertaking p r c k) k.priorPaid u.cut u.known k.demand (some (bondHearing p k))

def securityRows : List (Surety.Receipt String) :=
  ⟨contractId p,u.cut.day,.principal,k.priorPaid,some k.id⟩ ::
    ((y.state.thirdSuretyPayments.filter (fun entry => entry.payer == k.provider &&
      entry.receipt.under == some k.id && entry.receipt.amount != 0)).map (·.receipt)).reverse

def bondAvailable := k.ceiling - Surety.received (securityRows p u y k) u.cut.day
  (fun t => t.under = some k.id)

def bondCase (covered : Nat) : Assessment (SuretyConsistency.History String P) Unit :=
  let terms := {undertaking p r c k with debtor := u.incoming}
  let debt : Surety.Debt String P := ⟨contractId p,u.incoming,c.buyer,covered,{},k.demand⟩
  ⟨⟨terms,[debt],securityRows p u y k,none,bondHearing p k⟩,u.cut,u.known,()⟩

def assessBond (covered : Nat) :=
  let q := (bondCase p r c u y k covered).history
  q.terms.amount u.cut.day q.debts q.receipts none (some q.hearing)

def bondWitness (covered n : Nat) :=
  ∃ result, Witness SuretyConsistency.model (bondCase p r c u y k covered) result ∧
    result.ready ∧ result.surety = k.provider ∧ result.creditor = c.buyer ∧
    result.result = .ok n ∧ n ≤ covered ∧ n ≤ bondAvailable p u y k

theorem bond_exact (covered n : Nat) (clock : u.known.before u.cut = false) :
    assessBond p r c u y k covered = .ok n ↔ bondWitness p r c u y k covered n := by
  let q := bondCase p r c u y k covered
  have determines (result : SuretyConsistency.Outcome P)
      (w : Witness SuretyConsistency.model q result) :
      assessBond p r c u y k covered = result.result :=
    w.2 () (.silent,false) (.amount _) rfl
  constructor
  · intro read
    obtain ⟨result,w⟩ := SuretyConsistency.surety_realizable q clock
    have eq := (determines result w).symm.trans read
    obtain ⟨formed,limit⟩ := w.1.2.2.2.2 n eq
    let debt : Surety.Debt String P := ⟨contractId p,u.incoming,c.buyer,covered,{},k.demand⟩
    exact ⟨result,w,formed,w.1.2.1,w.1.2.2.1,eq,
      Surety.principal_bound q.history.terms debt u.cut.day q.history.receipts none
        (some q.history.hearing) n rfl read,limit k.ceiling rfl⟩
  · rintro ⟨result,w,_,_,_,eq,_⟩
    exact (determines result w).trans eq

end Obligations.Audit.BookCash
