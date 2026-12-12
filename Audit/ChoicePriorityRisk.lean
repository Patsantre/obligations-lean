import Audit.ChoiceBalanceTransfer
import Audit.AssignmentRiskConsistency

namespace Obligations.Audit.ChoicePriorityRisk
open ClaimTransfer Priority Consistency ChoiceBalanceTransfer

variable [DecidableEq K] [DecidableEq P]
variable (a : Assessment (ChoiceOfferFamily.File P A) Unit) (d : Deal K P)

def firstGrant (d : Deal K P) (n : Nat) : Grant K P := ⟨d.dealId,d.buyer,d.effective,n⟩

/-- The competing-grants model requires that the first grant transferred
the entire remaining right. Determine this from the earlier posting. -/
theorem whole_iff (n : Nat) (positive : 0 < n) (ordinary : d.character = .ordinary) :
    opening a.history.original.creditor d n = some ⟨d.buyer,n,0,0,0⟩ ↔ n ≤ d.amount := by
  simp [opening,Nat.ne_of_gt positive,ordinary]
  omega

def riskAssessment (n : Nat) (payment : Payment P Unit) (later : List (Grant K P))
    (facts : List (Knowledge K P)) (paid known complete : Surety.Moment) :
    Assessment (AssignmentRiskConsistency.History K P Unit) Unit :=
  ⟨⟨d.claimId,a.history.original.creditor,payment,firstGrant d n,later,facts,complete⟩,paid,known,()⟩

/-- The priority and receipt are independently established in the competition
file. The quantity in the winning grant is the same surviving balance as in
the transfer assessment and the reconstructed principal payment. -/
theorem joint (valid : ChoiceOfferFamily.domain a) (ok : ready a d) (ordinary : d.character = .ordinary)
    (received : Bool) (other : Nat) (directions : PaymentDirectionConsistency.Facts)
    (n : Nat) (positive : 0 < n) (whole : n ≤ d.amount)
    (live : ChoiceDirectionBalance.reachable a received other directions n)
    (race : Race K P Unit) (sameClaim : race.right.claim = (atTransfer a d n).history.claim)
    (id : K) (payment : Payment P Unit) (later : List (Grant K P)) (facts : List (Knowledge K P))
    (row : Entry K (Posting K P Unit)) (rows : List (Entry K (Posting K P Unit)))
    (cut known complete : Surety.Moment)
    (current : known.before cut = false) (covered : race.history.register.completeThrough.before known = false)
    (ledger : rowsThrough race.right.claim.id race.right.available cut race.history.payments true = .ok rows)
    (found : rows.find? (fun e => e.id == id) = some row)
    (cash : row.event = .pay payment ∨ row.event = .payAllocated payment 0)
    (payer : payment.payer = a.history.original.debtor) (amount : payment.quantity ≠ 0)
    (direct : payment.representsHolder = false)
    (priority : race.atTime row.time known = .ok ⟨some (firstGrant d n),later⟩)
    (supported : (AssignmentRiskConsistency.model K P Unit).admissible
      (riskAssessment a d n payment later facts row.time known complete)) :
    let openingResult : ClaimTransferConsistency.Result P := ⟨d.buyer,n,0,0,0⟩
    Except.ok (some openingResult) ∈ casesAtTransfer a received other directions d ∧
    Composition.Witness ClaimTransferConsistency.model (atTransfer a d n) openingResult ∧
    ∃ risk, race.riskAt id facts complete cut known = .ok (some risk) ∧
      Composition.Witness (AssignmentRiskConsistency.model K P Unit)
        (riskAssessment a d n payment later facts row.time known complete) risk ∧
      risk.earlier = firstGrant d n ∧ risk.amountPaid = payment.quantity := by
  have opened := (whole_iff a d n positive ordinary).mpr whole
  obtain zero | ⟨_,x,hx,w⟩ := (opening_exact a d ok n _).mp opened
  · omega
  · cases Option.some.inj hx
    refine ⟨(ChoiceBalanceTransfer.cases_exact a valid received other directions d ok _).mpr
      ⟨n,live,Or.inr ⟨positive,_,rfl,w⟩⟩,w,?_⟩
    let h := riskAssessment a d n payment later facts row.time known complete
    have right : race.right.claim.id = d.claimId := by rw [sameClaim]; rfl
    have creditor : race.right.claim.creditor = a.history.original.creditor := by rw [sameClaim]; rfl
    have debtor : payment.payer = race.right.claim.debtor := by rw [sameClaim]; exact payer
    have report := AssignmentRiskConsistency.receipt_risk race h.history id cut known rows row current
      covered ledger found cash debtor (Subsingleton.elim ..) amount direct priority right creditor supported
    obtain ⟨risk,witness⟩ := AssignmentRiskConsistency.risk_realizable h supported
    have check := witness.2 () () (.report _) rfl
    have raw := AssignmentRiskConsistency.payment_risk h.history row.time known supported
    exact ⟨risk,report.trans (raw.symm.trans check),witness,witness.1.1,witness.1.2.2.1⟩

/-- A partially transferred right requires separate evidence that the two
dispositions overlap. Keep those rows distinct from a fully transferred right
and from an extinguished balance. -/
inductive Scope where
  | exhausted | whole (amount : Nat) | split (assigned retained : Nat)
  deriving DecidableEq

def scope (amount n : Nat) : Scope :=
  if n = 0 then .exhausted else if n ≤ amount then .whole n else .split amount (n-amount)

def scopeCases (received : Bool) (other : Nat) (facts : PaymentDirectionConsistency.Facts) :=
  (ChoiceDirectionBalance.balanceCases (ChoiceOfferCredit.payment a received other) facts).map
    (fun row => row.map (scope d.amount))

theorem scopes_exact (valid : ChoiceOfferFamily.domain a) (received : Bool) (other : Nat)
    (facts : PaymentDirectionConsistency.Facts) (x : Scope) :
    Except.ok x ∈ scopeCases a d received other facts ↔
      ∃ n, ChoiceDirectionBalance.reachable a received other facts n ∧ scope d.amount n = x := by
  rw [scopeCases,List.mem_map]
  constructor
  · rintro ⟨prior,mem,h⟩
    cases prior with
    | error => contradiction
    | ok n => exact ⟨n,(ChoiceDirectionBalance.cases_reachable a valid received other facts n).mp mem,
        Except.ok.inj h⟩
  · rintro ⟨n,live,rfl⟩
    exact ⟨.ok n,(ChoiceDirectionBalance.cases_reachable a valid received other facts n).mpr live,rfl⟩

theorem registered :
    Paragraphs.Specializes (AssignmentRiskConsistency.model K P Unit)
      (Paragraphs.entry ⟨.succession,10⟩).statement :=
  .typeArg K (.typeArg P (.arg _ (.arg _ (.typeArg Unit .direct))))

private def deal : Deal Nat Nat := ⟨1,2,3,50,.ordinary,⟨7,0⟩⟩

example : scopeCases (exampleAssessment 60) deal true 100
    ⟨.dated 4 4,.unsecured,.unsecured,fun _ => false,.absent⟩ =
    [.ok (.whole 40),.ok (.split 50 50),.ok (.split 50 20)] := rfl

private def priorityOrder : Order Nat Nat := ⟨some (firstGrant deal 40),[⟨5,4,⟨8,0⟩,0⟩]⟩
private def knowledge : Knowledge Nat Nat := ⟨1,2,2,.knew,⟨8,0⟩,⟨11,0⟩⟩
private def flags (known : Surety.Moment) :=
  (priorityOrder.paymentRisk 1 2 ⟨1,4,(),12,false⟩ ⟨9,0⟩ [knowledge] ⟨9,0⟩ known).map
    (fun outcome => outcome.map (fun entry => (entry.amountPaid,entry.assignorBears,entry.recipientBears)))

example : flags ⟨10,0⟩ = .ok (some (12,false,false)) ∧ flags ⟨11,0⟩ = .ok (some (12,true,false)) :=
  ⟨rfl,rfl⟩

end Obligations.Audit.ChoicePriorityRisk
