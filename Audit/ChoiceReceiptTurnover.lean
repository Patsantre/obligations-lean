import Audit.ChoiceFormerReceipt
import Audit.RemittanceTurnover

namespace Obligations.Audit.ChoiceReceiptTurnover
open ClaimTransfer Bargain ChoiceBalanceTransfer ChoiceFormerReceipt Consistency
variable [DecidableEq K] [DecidableEq P]
variable (a : Assessment (ChoiceOfferFamily.File P A) Unit) (d : Deal K P) (r : Receipt K P)

def assessment (n : Nat) (s : Account K P n) (rule : CollectionRule) :
    Assessment (AssignmentTurnoverConsistency.History K P Unit n) Unit :=
  ⟨⟨{journal a d r n with collectionRule := rule},s,[],fun _ => none⟩,r.time,a.knownThrough,()⟩

def read (n : Nat) (rule : CollectionRule) (evidence : List (Attribution K P)) := do
  if a.knownThrough.before r.time then throw Issue.chronology
  let s ← (journal a d r n).atTime r.time
  return (s.discharged,turnover s {journal a d r n with collectionRule := rule} evidence a.knownThrough)

/-- No further remittance and no separate attribution evidence by the
knowledge cut. The contract's collection rule applies to the actual receipt. -/
theorem witness (n : Nat) (pos : 0 < n) (ok : ready a d) (ordinary : d.character = .ordinary)
    (cash : r.cash ≠ 0) (later : d.effective.before r.time = true)
    (known : a.knownThrough.before r.time = false) (b : Bool) (notice : protection a d r = .ok b)
    (rule : CollectionRule) :
    let part := min (min d.amount n) r.cash
    let low := if b then rule.share part else rule.share 0
    ∃ s, (journal a d r n).atTime r.time = .ok s ∧
      s.discharged = (if b then part else 0) ∧
      read a d r n rule [] = .ok (s.discharged,.ok ⟨low,rule.share part,0⟩) ∧
      Composition.Witness (AssignmentTurnoverConsistency.model K P Unit A n)
        (assessment a d r n s rule)
        (a.history.original.creditor,d.buyer,⟨low,rule.share part,0⟩) := by
  have lots := journal_lots a d r n pos ok ordinary cash later
  rw [notice] at lots
  cases h : (journal a d r n).atTime r.time with
  | error => simp [h,Except.map] at lots
  | ok s =>
    let v := assessment a d r n s rule
    have admissible : (AssignmentTurnoverConsistency.model K P Unit A n).admissible v := by
      intro id lot _
      exact ⟨rfl,fun _ hn => by contradiction⟩
    obtain ⟨out,w⟩ := AssignmentTurnoverConsistency.turnover_realizable v admissible (A := A)
    obtain ⟨old,buyer,amount,_⟩ := w.1
    have computed := AssignmentTurnoverConsistency.turnover_result v.history a.knownThrough admissible
    rw [← amount] at computed
    change turnover s {journal a d r n with collectionRule := rule} [] a.knownThrough = .ok out.2.2 at computed
    cases b <;> simp only [h,Except.map,Except.ok.injEq,Bool.false_eq_true,if_false,if_true,
      Prod.mk.injEq] at lots <;> obtain ⟨discharged,entries⟩ := lots
    all_goals
      simp [turnover,entries,Turnover.addLot,AtOld.owed,AtOld.forwarded,List.eraseDups,
        List.eraseDups.loop,bind,Except.bind,pure,Except.pure] at computed
      refine ⟨s,rfl,discharged,?_,?_⟩
      · simp [read,known,h,turnover,entries,Turnover.addLot,AtOld.owed,AtOld.forwarded,List.eraseDups,
          List.eraseDups.loop,bind,Except.bind,pure,Except.pure]
      obtain ⟨who,to,what⟩ := out
      simp only at old buyer computed
      cases old; cases buyer; cases computed
      exact w

/-- A dated attribution of part of a misdirected receipt affects the
assignor's account once known. The debtor's discharge stays zero. -/
theorem classified (n : Nat) (pos : 0 < n) (ok : ready a d) (ordinary : d.character = .ordinary)
    (cash : r.cash ≠ 0) (later : d.effective.before r.time = true)
    (known : a.knownThrough.before r.time = false) (notice : protection a d r = .ok false)
    (rule : CollectionRule) (q : Nat) (stamp : Surety.Moment) :
    let part := min (min d.amount n) r.cash
    let doc : Attribution K P := ⟨d.dealId,d.claimId,r.id,a.history.original.creditor,d.buyer,q,stamp⟩
    read a d r n rule [doc] = .ok (0,if a.knownThrough.before stamp then
      .ok ⟨rule.share 0,rule.share part,0⟩ else if q > part then .error .receiptEvidence
      else .ok ⟨rule.share q,rule.share q,0⟩) := by
  have lots := journal_lots a d r n pos ok ordinary cash later
  rw [notice] at lots
  cases h : (journal a d r n).atTime r.time with
  | error => simp [h,Except.map] at lots
  | ok s =>
    simp [h,Except.map] at lots
    obtain ⟨paid,entries⟩ := lots
    simp only [read,known,Bool.false_eq_true,if_false,h,bind,Except.bind,pure,Except.pure,paid]
    cases clock : a.knownThrough.before stamp <;>
      by_cases over : q > min (min d.amount n) r.cash <;>
      simp [read,known,h,paid,turnover,entries,Turnover.addLot,AtOld.owed,AtOld.forwarded,journal,file,
        atTransfer,clock,over,List.eraseDups,List.eraseDups.loop,bind,Except.bind,pure,Except.pure]

open FormerCreditorPayment (Remittance remit sent)

theorem remittance (n : Nat) (pos : 0 < n) (ok : ready a d) (ordinary : d.character = .ordinary)
    (cash : r.cash ≠ 0) (later : d.effective.before r.time = true)
    (b : Bool) (notice : protection a d r = .ok b) (rule : CollectionRule)
    (rs : List (Remittance K)) (ev : List (Attribution K P)) :
    let f := {journal a d r n with collectionRule := rule}
    let part := min (min d.amount n) r.cash
    ∃ s, (journal a d r n).atTime r.time = .ok s ∧
      ((∃ last, remit f r.id s rs = .ok last) ↔ sent rs ≤ (if b then part else r.cash)) ∧
      ∀ last, remit f r.id s rs = .ok last →
        last.discharged = (if b then part else min (sent rs) (min d.amount n)) ∧
        last.retained = n - min d.amount n ∧
        turnover last f ev a.knownThrough =
          (turnover s f ev a.knownThrough).map (RemittanceTurnover.afterPayment (sent rs)) := by
  dsimp only
  let f := {journal a d r n with collectionRule := rule}
  let part := min (min d.amount n) r.cash
  let lot : AtOld := if b then {credited := part} else {misdirected := r.cash,possibleAssigned := part}
  have lots := journal_lots a d r n pos ok ordinary cash later
  rw [notice] at lots
  cases h : (journal a d r n).atTime r.time with
  | error => simp [h,Except.map] at lots
  | ok s =>
    have data : s.discharged = (if b then part else 0) ∧ s.atOld = [(r.id,lot)] := by
      cases b <;> simpa [part,lot,h,Except.map] using lots
    obtain ⟨unused,passed,retained⟩ := journal_remittance_fields a d r n pos ok ordinary cash later s h
    have lookup : s.atOld.lookup r.id = some lot := by simp [data.2,List.lookup]
    have distinct : f.claim.creditor ≠ f.proposal.move.toParty := Ne.symm ok.2.2.1
    have feasible := FormerCreditorPayment.remittance_succeeds_iff f r.id s rs lot lookup unused passed distinct
    refine ⟨s,rfl,?_,?_⟩
    · cases b <;> simpa [lot,part] using feasible
    · intro last run
      have maxSent := feasible.mp ⟨last,run⟩
      obtain ⟨left,keep,_,_⟩ := RemittanceTurnover.same_book f r.id s last rs lot lookup unused passed distinct
        run ev a.knownThrough
      refine ⟨?_,keep.trans retained,RemittanceTurnover.single_receipt_turnover f r.id s last rs lot
        data.2 unused passed distinct run ev a.knownThrough⟩
      have bal : s.remaining + s.discharged = n := s.balanced
      have finalBal : last.remaining + last.discharged = n := last.balanced
      have paid := data.1
      unfold Account.holderBalance at left
      cases b with
      | true =>
        change sent rs ≤ part + 0 at maxSent
        have empty : sent rs - part = 0 := Nat.sub_eq_zero_of_le (by simpa using maxSent)
        change last.remaining = s.remaining - min (sent rs - part) _ at left
        simp [empty] at left
        change s.discharged = part at paid
        change last.discharged = part
        exact (Nat.add_left_cancel ((congrArg (fun x => x + last.discharged) left.symm).trans
          (finalBal.trans bal.symm))).trans paid
      | false =>
        change s.discharged = 0 at paid
        have start : s.remaining = n := by simpa [paid] using bal
        have room : s.remaining - s.retained = min d.amount n := by
          rw [start,retained]
          exact Nat.sub_sub_self (Nat.min_le_right ..)
        change last.remaining = s.remaining - min (sent rs - 0) _ at left
        rw [room,start,Nat.sub_zero] at left
        let applied := min (sent rs) (min d.amount n)
        have cap : applied ≤ n := Nat.le_trans (Nat.min_le_right ..) (Nat.min_le_right ..)
        change last.discharged = applied
        rw [left] at finalBal
        exact Nat.add_left_cancel (finalBal.trans (Nat.sub_add_cancel cap).symm)

private def sample := {exampleAssessment 60 with knownThrough := ⟨9,0⟩}
private def deal : Deal Nat Nat := ⟨1,2,3,50,.ordinary,⟨7,0⟩⟩
private def message : Notice Nat Nat :=
  {deal := 2,right := 1,sender := 2,addressedTo := 1,namedCreditor := 3,identifiesScope := true,
   form := .signedPaper,sent := ⟨7,1⟩,delivery := .received ⟨8,0⟩}
private def receipt : Receipt Nat Nat := ⟨4,⟨9,0⟩,30,[message],[]⟩

example : read sample deal {receipt with notices := []} 70 .all [] = .ok (30,.ok ⟨30,30,0⟩) ∧
    read sample deal receipt 70 .all [] = .ok (0,.ok ⟨0,30,0⟩) ∧
    read sample deal receipt 70 .all [⟨2,1,4,2,3,12,⟨9,0⟩⟩] = .ok (0,.ok ⟨12,12,0⟩) ∧
    read sample deal receipt 70 .all [⟨2,1,4,2,3,31,⟨9,0⟩⟩] = .ok (0,.error .receiptEvidence) :=
  ⟨rfl,rfl,rfl,rfl⟩

private def laterBook (r : Receipt Nat Nat) (cash : Nat) :=
  let f := journal sample deal r 70
  let forward : Entry Nat (Posting Nat Nat Unit) :=
    ⟨1,5,⟨10,0⟩,.forward r.id ⟨2,3,(),cash,false⟩⟩
  let full := {f with completeThrough := ⟨10,0⟩,payments := f.payments ++ [forward]}
  (full.atTime ⟨10,0⟩).map fun s => (s.discharged,s.holderBalance,s.retained,turnover s full [] ⟨10,0⟩)

example : laterBook {receipt with notices := []} 12 = .ok (30,20,20,.ok ⟨18,18,12⟩) ∧
    laterBook receipt 12 = .ok (12,38,20,.ok ⟨0,18,12⟩) ∧
    laterBook receipt 31 = .error .unsupportedRemittance := ⟨rfl,rfl,rfl⟩

end Obligations.Audit.ChoiceReceiptTurnover
