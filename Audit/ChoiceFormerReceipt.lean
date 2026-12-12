import Audit.ChoiceBalanceTransfer
import Audit.FormerCreditorPayment

namespace Obligations.Audit.ChoiceFormerReceipt
open ClaimTransfer ChoiceBalanceTransfer ChoiceOfferFamily Consistency

structure Receipt (K P : Type) where
  id : K
  time : Surety.Moment
  cash : Nat
  notices : List (Notice K P)
  proofs : List (TransferProof K P)

def file (a : Assessment (ChoiceOfferFamily.File P A) Unit) (d : Deal K P) (n : Nat) (r : Receipt K P) :
    ClaimTransfer.File K P Unit :=
  {claim := (atTransfer a d n).history.claim,opening := d.effective,completeThrough := r.time
   opensBeforeEntries := true
   proposal := {id := d.dealId, move :=
     ⟨d.claimId,a.history.original.debtor,a.history.original.creditor,d.buyer,d.effective⟩,
                route := .agreement true true}
   scope := {principal := .amount d.amount},notices := r.notices,proofs := r.proofs}

private def account (d : Deal K P) (n : Nat) : Account K P n :=
  {holder := d.buyer,remaining := n,discharged := 0,retained := n - min d.amount n,balanced := rfl,
   withinRemaining := Nat.sub_le ..,finding := .passed,splitAtTransfer := min d.amount n < n}

variable [DecidableEq K] [DecidableEq P]
variable (a : Assessment (ChoiceOfferFamily.File P A) Unit) (d : Deal K P) (r : Receipt K P)

private theorem move (n : Nat) (pos : 0 < n) (ok : ready a d) (ordinary : d.character = .ordinary) :
    (file a d n r).move (Account.opening (file a d n r).claim) = .ok (account d n) := by
  obtain ⟨_,_,buyer,distinct,_,amt⟩ := ok
  have gt : 0 < min d.amount n := by omega
  simp [file,atTransfer,File.move,Account.opening,Scope.divide,Portion.resolve,Division.forDestination,
    Account.afterAcquisition,Proposal.atTime,Route.established,Finding.passes,account,
    Surety.Moment.before,ordinary,buyer.symm,distinct,Nat.ne_of_gt pos,Nat.ne_of_gt gt,
    bind,Except.bind,pure,Except.pure]

def row (a : Assessment (ChoiceOfferFamily.File P A) Unit) (d : Deal K P) (r : Receipt K P) :
    Entry K (Posting K P Unit) :=
  ⟨d.claimId,r.id,r.time,.payAllocated ⟨a.history.original.debtor,a.history.original.creditor,(),r.cash,false⟩ 0⟩

def protection (a : Assessment (ChoiceOfferFamily.File P A) Unit) (d : Deal K P) (r : Receipt K P) :=
  let f := file a d 0 r
  show Except Issue Bool from do
    let reports ← noticeResults r.notices f.proposal r.time r.proofs
    consistentNotice (reports.map fun (n : NoticeResult) => n.state = .absent || n.state = .oldAgain)

def process (a : Assessment (ChoiceOfferFamily.File P A) Unit) (d : Deal K P) (n : Nat) (r : Receipt K P) := do
  let f := file a d n r
  let s ← f.move (Account.opening f.claim)
  let t ← f.post s (row a d r)
  return (t.holderBalance,t.retained,t.discharged,t.atOld.lookup r.id)

theorem process_exact (n : Nat) (pos : 0 < n) (ok : ready a d) (ordinary : d.character = .ordinary)
    (cash : r.cash ≠ 0) :
    process a d n r = (protection a d r).map (fun allowed =>
      let part := min d.amount n
      let credited := min part r.cash
      if allowed then (part-credited,n-part,credited,some {credited := credited})
      else (part,n-part,0,some {misdirected := r.cash,possibleAssigned := credited})) := by
  have post := File.postFormer (file a d n r) (account d n) r.id r.time r.cash cash rfl
    (Ne.symm ok.2.2.1) (Ne.symm ok.2.2.2.2.1) rfl
  simp only [process]
  rw [move a d r n pos ok ordinary]
  change ((file a d n r).post (account d n) (row a d r)).bind _ = _
  rw [show (file a d n r).post (account d n) (row a d r) = _ from post]
  unfold protection
  simp only [file]
  generalize noticeResults r.notices _ r.time r.proofs = reports
  cases reports with
  | error => rfl
  | ok rs =>
    simp only [bind,Except.bind]
    generalize consistentNotice _ = answer
    cases answer with
    | error => rfl
    | ok b =>
      have cap := Nat.min_le_right d.amount n
      have hb : n - (n - min d.amount n) = min d.amount n := by omega
      cases b <;> simp [Except.bind,pure,Except.pure,Except.map,account,Account.credit,
        Account.holderBalance,Account.storeOld,List.lookup,hb] <;> omega

def journal (n : Nat) : ClaimTransfer.File K P Unit :=
  {file a d n r with payments := [row a d r]}

private theorem receipt_rows (n : Nat) (later : d.effective.before r.time = true) :
    (journal a d r n).paymentRows r.time = .ok [row a d r] := by
  have self : r.time.before r.time = false := by simp [Surety.Moment.before]
  simp [journal,File.paymentRows,rowsThrough,ForIn.forIn,List.forIn,List.forIn.loop,
    row,file,atTransfer,self,later,pure,Except.pure,bind,Except.bind]
  rfl

private theorem journal_state (n : Nat) (pos : 0 < n) (ok : ready a d) (ordinary : d.character = .ordinary)
    (cash : r.cash ≠ 0) (later : d.effective.before r.time = true) :
    (journal a d r n).atTime r.time = (file a d n r).post (account d n) (row a d r) := by
  have rev : r.time.before d.effective = false := by
    simp [Surety.Moment.before] at later ⊢
    omega
  have self : r.time.before r.time = false := by simp [Surety.Moment.before]
  let j := journal a d r n
  have initial : (r.time.before j.opening || !j.includesMove j.proposal.move.effective) = false := by
    simp [j,journal,file,File.includesMove,rev]
  have complete : j.completeThrough.before r.time = false := self
  have moved : j.move (Account.opening j.claim) = .ok (account d n) := move a d r n pos ok ordinary
  have post := File.postFormer (file a d n r) (account d n) r.id r.time r.cash cash rfl
    (Ne.symm ok.2.2.1) (Ne.symm ok.2.2.2.2.1) rfl
  change ((file a d n r).post (account d n) (row a d r)) = _ at post
  change j.atTime r.time = _
  have checkRow : (row a d r).time.before j.proposal.move.effective = false := rev
  have status : (Account.opening j.claim : Account K P n).finding = .beforeTransfer := rfl
  simp only [File.atTime,initial,complete,Bool.false_eq_true,if_false,receipt_rows a d r n later,
    ForIn.forIn,List.forIn,List.forIn.loop,status,checkRow,Bool.not_false,
    Bool.true_and,if_true,moved,bind,Except.bind,pure,Except.pure]
  have agree : j.post (account d n) (row a d r) = (file a d n r).post (account d n) (row a d r) := rfl
  rw [agree]
  cases posted : (file a d n r).post (account d n) (row a d r) with
  | error err => rfl
  | ok t =>
    have preserved : t.finding = .passed := by
      rw [posted] at post
      generalize noticeResults (file a d n r).notices (file a d n r).proposal r.time (file a d n r).proofs = reports at post
      cases reports with
      | error => contradiction
      | ok rs =>
        simp only [bind,Except.bind] at post
        generalize consistentNotice _ = choice at post
        cases choice with
        | error => contradiction
        | ok b => cases b <;> cases post <;> rfl
    simp [preserved,Except.map]

/-- The accounting file has exactly one receipt lot, from the same
notice decision as the principal discharged by the receipt. -/
private theorem journal_posted (n : Nat) (pos : 0 < n) (ok : ready a d) (ordinary : d.character = .ordinary)
    (cash : r.cash ≠ 0) (later : d.effective.before r.time = true) :
    (journal a d r n).atTime r.time = (protection a d r).map (fun allowed =>
      let before := account d n
      let used := min before.holderBalance r.cash
      if allowed then (before.credit r.cash).storeOld r.id {credited := used}
      else before.storeOld r.id {misdirected := r.cash,possibleAssigned := used}) := by
  rw [journal_state a d r n pos ok ordinary cash later]
  have h := File.postFormer (file a d n r) (account d n) r.id r.time r.cash cash rfl
    (Ne.symm ok.2.2.1) (Ne.symm ok.2.2.2.2.1) rfl
  change (file a d n r).post (account d n) (row a d r) = _ at h
  rw [h]
  unfold protection
  simp only [file]
  generalize noticeResults r.notices _ r.time r.proofs = reports
  cases reports with
  | error => rfl
  | ok rs =>
    simp only [bind,Except.bind]
    generalize consistentNotice _ = choice
    cases choice with
    | error => rfl
    | ok b => cases b <;> rfl

theorem journal_lots (n : Nat) (pos : 0 < n) (ok : ready a d) (ordinary : d.character = .ordinary)
    (cash : r.cash ≠ 0) (later : d.effective.before r.time = true) :
    ((journal a d r n).atTime r.time).map (fun t => (t.discharged,t.atOld)) =
      (protection a d r).map (fun allowed =>
        let used := min (min d.amount n) r.cash
        if allowed then (used,[(r.id,{credited := used})])
        else (0,[(r.id,{misdirected := r.cash,possibleAssigned := used})])) := by
  rw [journal_posted a d r n pos ok ordinary cash later]
  cases protection a d r with
  | error => rfl
  | ok b =>
    have hb : n - (n - min d.amount n) = min d.amount n := by omega
    cases b <;> simp [Except.map,account,Account.credit,Account.holderBalance,Account.storeOld,hb]

theorem journal_remittance_fields (n : Nat) (pos : 0 < n) (ok : ready a d)
    (ordinary : d.character = .ordinary) (cash : r.cash ≠ 0) (later : d.effective.before r.time = true)
    (s : Account K P n) (h : (journal a d r n).atTime r.time = .ok s) :
    s.atAgents.lookup r.id = none ∧ s.finding = .passed ∧ s.retained = n - min d.amount n := by
  rw [journal_posted a d r n pos ok ordinary cash later] at h
  cases b : protection a d r with
  | error => simp [b,Except.map] at h
  | ok v => cases v <;> simp [b,Except.map] at h <;> subst s <;> exact ⟨rfl,rfl,rfl⟩

theorem journal_process (n : Nat) (pos : 0 < n) (ok : ready a d) (ordinary : d.character = .ordinary)
    (cash : r.cash ≠ 0) (later : d.effective.before r.time = true) :
    ((journal a d r n).atTime r.time).map (fun t =>
      (t.holderBalance,t.retained,t.discharged,t.atOld.lookup r.id)) = process a d n r := by
  rw [journal_state a d r n pos ok ordinary cash later]
  simp only [process,move a d r n pos ok ordinary,bind,Except.bind,pure,Except.pure]
  cases (file a d n r).post (account d n) (row a d r) <;> rfl

/-- The later receipt is already in the file, but cannot change the
account on any cut from the transfer up to (and excluding) the receipt. -/
theorem before_receipt (n : Nat) (pos : 0 < n) (ok : ready a d) (ordinary : d.character = .ordinary)
    (cut : Surety.Moment) (fromMove : cut.before d.effective = false)
    (pending : cut.before r.time = true) :
    ((journal a d r n).atTime cut).map (fun t => (t.holder,t.holderBalance,t.retained,t.discharged)) =
      .ok (d.buyer,min d.amount n,n - min d.amount n,0) := by
  let j := journal a d r n
  have complete : j.completeThrough.before cut = false := by
    change r.time.before cut = false
    simp [Surety.Moment.before] at pending ⊢
    omega
  have initial : (cut.before j.opening || !j.includesMove j.proposal.move.effective) = false := by
    simp [j,journal,file,File.includesMove,fromMove]
  have noRows : j.paymentRows cut = .ok [] := by
    simp [j,journal,File.paymentRows,rowsThrough,ForIn.forIn,List.forIn,List.forIn.loop,
      row,file,atTransfer,pending,pure,Except.pure,bind,Except.bind]
  have moved : j.move (Account.opening j.claim) = .ok (account d n) := move a d r n pos ok ordinary
  have arrived : cut.before j.proposal.move.effective = false := fromMove
  have status : (Account.opening j.claim : Account K P n).finding = .beforeTransfer := rfl
  change (j.atTime cut).map _ = _
  simp [File.atTime,initial,complete,noRows,ForIn.forIn,List.forIn,List.forIn.loop,status,arrived,
    moved,bind,Except.bind,pure,Except.pure,Except.map,account,Account.holderBalance]
  omega

/-- Each row preserves the direction error, the absence of an outstanding
claim, or the result (including notice errors) of the later receipt. -/
def casesAfter (received : Bool) (other : Nat) (facts : PaymentDirectionConsistency.Facts) :=
  (ChoiceDirectionBalance.balanceCases (ChoiceOfferCredit.payment a received other) facts).map fun prior =>
    prior.map fun n => if n = 0 then none else some (if !d.effective.before r.time || a.knownThrough.before r.time
      then .error .chronology else ((journal a d r n).atTime r.time).map (fun t =>
        (t.holderBalance,t.retained,t.discharged,t.atOld.lookup r.id)))

theorem cases_after_exact (valid : domain a) (ok : ready a d) (ordinary : d.character = .ordinary)
    (afterMove : d.effective.before r.time = true) (known : a.knownThrough.before r.time = false)
    (cash : r.cash ≠ 0) (received : Bool) (other : Nat) (facts : PaymentDirectionConsistency.Facts)
    (result : Except Issue (Nat × Nat × Nat × Option AtOld)) :
    (.ok (some result)) ∈ casesAfter a d r received other facts ↔
      ∃ n, 0 < n ∧ ChoiceDirectionBalance.reachable a received other facts n ∧
        (protection a d r).map (fun allowed =>
          let part := min d.amount n
          let credited := min part r.cash
          if allowed then (part-credited,n-part,credited,some {credited := credited})
          else (part,n-part,0,some {misdirected := r.cash,possibleAssigned := credited})) = result := by
  rw [casesAfter,List.mem_map]
  constructor
  · rintro ⟨prior,mem,eq⟩
    cases prior with
    | error => contradiction
    | ok n =>
      by_cases zero : n = 0
      · simp [Except.map,zero] at eq
      · have pos : 0 < n := by omega
        simp only [Except.map,afterMove,known,Bool.not_true,Bool.false_or,Bool.false_eq_true,zero,if_false,Except.ok.injEq,Option.some.injEq] at eq
        exact ⟨n,pos,(ChoiceDirectionBalance.cases_reachable a valid received other facts n).mp mem,
          (process_exact a d r n pos ok ordinary cash).symm.trans
            ((journal_process a d r n pos ok ordinary cash afterMove).symm.trans eq)⟩
  · rintro ⟨n,pos,live,eq⟩
    exact ⟨.ok n,(ChoiceDirectionBalance.cases_reachable a valid received other facts n).mpr live,
      by simp only [Except.map,afterMove,known,Bool.not_true,Bool.false_or,Bool.false_eq_true,Nat.ne_of_gt pos,if_false,Except.ok.injEq,Option.some.injEq]; exact (journal_process a d r n pos ok ordinary cash afterMove).trans ((process_exact a d r n pos ok ordinary cash).trans eq)⟩

private theorem same_rows_same_account (f : ClaimTransfer.File K P Unit)
    (payments : List (Entry K (Posting K P Unit))) (cut : Surety.Moment)
    (same : ({f with payments} : ClaimTransfer.File K P Unit).paymentRows cut = f.paymentRows cut) :
    ({f with payments} : ClaimTransfer.File K P Unit).atTime cut = f.atTime cut := by
  unfold File.atTime
  rw [same]
  rfl

theorem duplicate_receipt (n : Nat) (cut : Surety.Moment) :
    ({journal a d r n with payments := [row a d r,row a d r]} : ClaimTransfer.File K P Unit).atTime cut =
      (journal a d r n).atTime cut := by
  apply same_rows_same_account
  let e := row a d r
  let f := file a d n r
  change rowsThrough f.claim.id f.opening cut [e,e] f.opensBeforeEntries =
    rowsThrough f.claim.id f.opening cut [e] f.opensBeforeEntries
  by_cases includeRow : (e.right = f.claim.id ∧ cut.before e.time = false) ∧
      (f.opening.before e.time = true ∨ f.opensBeforeEntries = true ∧ f.opening = e.time)
  · simp [rowsThrough,ForIn.forIn,List.forIn,List.forIn.loop,includeRow,bind,Except.bind,pure,Except.pure]
    have found : List.find? (fun x : Entry K (Posting K P Unit) => decide (x.id = e.id)) [e] = some e := by simp [List.find?]
    conv =>
      lhs
      pattern List.find? _ _
      change List.find? (fun x : Entry K (Posting K P Unit) => decide (x.id = e.id)) [e]
      rw [found]
    simp
  · simp [rowsThrough,ForIn.forIn,List.forIn,List.forIn.loop,includeRow,bind,Except.bind,pure,Except.pure]

private def sample := {exampleAssessment 60 with knownThrough := ⟨9,0⟩}
private def assignment : Deal Nat Nat := ⟨1,2,3,50,.ordinary,⟨7,0⟩⟩
private def receipt : Receipt Nat Nat := ⟨4,⟨9,0⟩,30,[],[]⟩
private def message : Notice Nat Nat :=
  {deal := 2,right := 1,sender := 2,addressedTo := 1,namedCreditor := 3,identifiesScope := true,
   form := .signedPaper,sent := ⟨7,1⟩,delivery := .received ⟨8,0⟩}

example :
    process sample assignment 70 receipt = .ok (20,20,30,some {credited := 30}) ∧
    process sample assignment 70 {receipt with notices := [message]} =
      .ok (50,20,0,some {misdirected := 30,possibleAssigned := 30}) ∧
    process sample assignment 70 {receipt with notices := [{message with delivery := .unproved}]} =
      .error .noticeEvidence := ⟨rfl,rfl,rfl⟩

example :
    casesAfter sample assignment receipt true 100
      ⟨.dated 4 4,.unsecured,.unsecured,fun _ => false,.absent⟩ =
      [.ok (some (.ok (10,0,30,some {credited := 30}))),
       .ok (some (.ok (20,50,30,some {credited := 30}))),
       .ok (some (.ok (20,20,30,some {credited := 30})))] := rfl

end Obligations.Audit.ChoiceFormerReceipt
