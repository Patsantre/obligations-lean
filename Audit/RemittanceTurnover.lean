import Audit.FormerCreditorPayment
import Audit.AssignmentTurnoverConsistency

namespace Obligations.Audit.RemittanceTurnover
open ClaimTransfer Bargain FormerCreditorPayment
open Surety (Moment)

variable {K P I : Type} [DecidableEq K] [DecidableEq P] [DecidableEq I]

/-- Расчёт относится к одному исходному поступлению. Переданная сумма
уменьшает каждую из двух границ остатка только до нуля. -/
def afterPayment (amount : Nat) (t : Turnover) : Turnover :=
  ⟨t.least-amount,t.most-amount,t.handed+amount⟩

private theorem update_lot (rule : CollectionRule) (deal right id : K) (old holder : P)
    (evidence : List (Attribution K P)) (known : Moment) (lot final : AtOld) (amount : Nat)
    (bound : final.possibleAssigned = lot.possibleAssigned) (handed : final.forwarded = lot.forwarded+amount)
    (owed : ∀ q, final.owed rule q = lot.owed rule q - amount) :
    ({} : Turnover).addLot rule deal right id old holder final evidence known =
      (({} : Turnover).addLot rule deal right id old holder lot evidence known).map (afterPayment amount) := by
  simp only [Turnover.addLot,bind,Except.bind,pure,Except.pure,Except.map,Nat.zero_add,afterPayment,bound,handed,owed]
  generalize (List.map Attribution.qualified _).eraseDups = reports
  cases reports with
  | nil => simp [bind,Except.bind,pure,Except.pure,Except.map,afterPayment,bound,handed,owed]
  | cons q qs =>
    cases qs with
    | nil =>
      by_cases over : lot.possibleAssigned < q <;> simp [over]
    | cons => rfl

theorem same_book (f : File K P I) (origin : K) (s last : Account K P f.claim.quantity)
    (rs : List (Remittance K)) (lot : AtOld) (found : s.atOld.lookup origin = some lot)
    (unused : s.atAgents.lookup origin = none) (passed : s.finding = .passed)
    (distinct : f.claim.creditor ≠ f.proposal.move.toParty) (run : remit f origin s rs = .ok last)
    (evidence : List (Attribution K P)) (known : Moment) :
    let total := sent rs
    let fresh := min (total - lot.credited) s.holderBalance
    last.remaining = s.remaining - fresh ∧ last.retained = s.retained ∧
      last.receivedBy f.proposal.move.toParty = s.receivedBy f.proposal.move.toParty + (min total lot.credited + fresh) ∧
      ∃ final, last.atOld.lookup origin = some final ∧
        ({} : Turnover).addLot f.collectionRule f.proposal.id f.claim.id origin f.claim.creditor
            f.proposal.move.toParty final evidence known =
          (({} : Turnover).addLot f.collectionRule f.proposal.id f.claim.id origin f.claim.creditor
            f.proposal.move.toParty lot evidence known).map (afterPayment total) := by
  obtain ⟨final,located,bound,handed,owed⟩ := remitted_lot f origin s last rs lot found unused passed distinct run
  have within := (remittance_succeeds_iff f origin s rs lot found unused passed distinct).mp ⟨last,run⟩
  have totals := remittance_totals f origin s rs lot found unused passed distinct
  simp only [run,Except.map,Nat.not_lt_of_ge within,if_false,Except.ok.injEq,Prod.mk.injEq] at totals
  exact ⟨totals.1,totals.2.1,totals.2.2,final,located,update_lot _ _ _ _ _ _ _ _ _ _ _ bound handed (owed _)⟩

private theorem turnover_single (f : File K P I) (s : Account K P face) (id : K) (lot : AtOld)
    (rows : s.atOld = [(id,lot)]) (ev : List (Attribution K P)) (t : Moment) :
    turnover s f ev t = ({} : Turnover).addLot f.collectionRule f.proposal.id f.claim.id id f.claim.creditor
      f.proposal.move.toParty lot ev t := by
  simp only [turnover,rows,List.foldlM_cons,List.foldlM_nil]
  cases ({} : Turnover).addLot f.collectionRule f.proposal.id f.claim.id id f.claim.creditor
      f.proposal.move.toParty lot ev t <;> rfl

theorem single_receipt_turnover (f : File K P I) (origin : K) (s last : Account K P f.claim.quantity)
    (rs : List (Remittance K)) (lot : AtOld) (rows : s.atOld = [(origin,lot)])
    (unused : s.atAgents.lookup origin = none) (passed : s.finding = .passed)
    (distinct : f.claim.creditor ≠ f.proposal.move.toParty) (run : remit f origin s rs = .ok last)
    (evidence : List (Attribution K P)) (known : Moment) :
    turnover last f evidence known = (turnover s f evidence known).map (afterPayment (sent rs)) := by
  have found : s.atOld.lookup origin = some lot := by simp [rows,List.lookup]
  obtain ⟨_,_,_,final,lookup,formula⟩ := same_book f origin s last rs lot found unused passed distinct run evidence known
  obtain ⟨other,newRows⟩ := single_remitted_lot f origin s last rs lot rows unused passed distinct run
  rw [newRows] at lookup
  simp [List.lookup] at lookup
  subst other
  rw [turnover_single _ _ _ _ rows,turnover_single _ _ _ _ newRows,formula]

open AssignmentTurnoverConsistency (combine)

def receiptResult (f : File K P I) (ev : List (Attribution K P)) (t : Moment)
    (row : K × AtOld) : Except Problem Turnover :=
  ({} : Turnover).addLot f.collectionRule f.proposal.id f.claim.id row.1 f.claim.creditor
    f.proposal.move.toParty row.2 ev t

private theorem add_receipt (f : File K P I) (ev : List (Attribution K P)) (t : Moment)
    (a : Turnover) (row : K × AtOld) :
    a.addLot f.collectionRule f.proposal.id f.claim.id row.1 f.claim.creditor
        f.proposal.move.toParty row.2 ev t = (receiptResult f ev t row).map (combine a) := by
  simp only [receiptResult,Turnover.addLot, bind, Except.bind,pure,Except.pure,Except.map,combine,Nat.zero_add]
  generalize (List.map Attribution.qualified _).eraseDups = reports
  cases reports with
  | nil => rfl
  | cons n rest =>
    cases rest with
    | nil => by_cases over : n > row.2.possibleAssigned <;> simp [over]
    | cons => rfl

/-- Итог каждой записи вычисляется независимо по сведениям на одну и ту же дату. -/
def sumReceipts (f : File K P I) (ev : List (Attribution K P)) (t : Moment) :
    List (K × AtOld) → Except Problem Turnover
  | [] => .ok {}
  | row :: rest => do
    let amount ← receiptResult f ev t row
    return combine amount (← sumReceipts f ev t rest)

theorem turnover_by_receipt (f : File K P I) (s : Account K P face)
    (ev : List (Attribution K P)) (t : Moment) :
    turnover s f ev t = sumReceipts f ev t s.atOld := by
  unfold turnover
  have fold (rows : List (K × AtOld)) (a : Turnover) :
      rows.foldlM (fun acc row => acc.addLot f.collectionRule f.proposal.id f.claim.id row.1
        f.claim.creditor f.proposal.move.toParty row.2 ev t) a =
        (sumReceipts f ev t rows).map (combine a) := by
    induction rows generalizing a with
    | nil => cases a; rfl
    | cons row rest ih =>
      simp only [List.foldlM_cons,sumReceipts]
      rw [add_receipt f ev t a row]
      cases receiptResult f ev t row <;>
        simp only [Except.map,bind,Except.bind,ih] <;> cases sumReceipts f ev t rest <;>
          simp [Except.map,bind,Except.bind,pure,Except.pure,combine,Nat.add_assoc]
  rw [fold]
  cases sumReceipts f ev t s.atOld <;> simp [Except.map,combine]

private theorem receipt_error (f : File K P I) (ev : List (Attribution K P)) (t : Moment)
    (row : K × AtOld) (err : Problem) (bad : receiptResult f ev t row = .error err) :
    err = .receiptEvidence := by
  simp only [receiptResult,Turnover.addLot, bind,Except.bind,pure,Except.pure] at bad
  generalize (List.map Attribution.qualified _).eraseDups = reports at bad
  cases reports with
  | nil => contradiction
  | cons n rest =>
    cases rest with
    | nil => by_cases over : n > row.2.possibleAssigned <;> simp_all [over]
    | cons => simpa using bad.symm

private theorem sum_error (f : File K P I) (ev : List (Attribution K P)) (t : Moment)
    (rows : List (K × AtOld)) :
    sumReceipts f ev t rows = .error .receiptEvidence ↔
      ∃ row ∈ rows, receiptResult f ev t row = .error .receiptEvidence := by
  induction rows with
  | nil => simp [sumReceipts]
  | cons row rest ih =>
    cases h : receiptResult f ev t row with
    | error err => cases receipt_error f ev t row err h; simp [sumReceipts,h,bind,Except.bind]
    | ok val =>
      simp [sumReceipts,h,bind,Except.bind,pure,Except.pure,List.mem_cons] at *
      cases hs : sumReceipts f ev t rest <;> simp_all

theorem turnover_evidence_error_iff (f : File K P I) (s : Account K P face)
    (ev : List (Attribution K P)) (t : Moment) :
    turnover s f ev t = .error .receiptEvidence ↔
      ∃ row ∈ s.atOld, receiptResult f ev t row = .error .receiptEvidence := by
  rw [turnover_by_receipt,sum_error]

/-- Две разные квалификации по одной записи исключают расчёт и на любой
последующей дате, пока оба документа остаются в деле. -/
theorem conflicting_reports_persist (f : File K P I) (s : Account K P face) (id : K) (lot : AtOld)
    (row : (id,lot) ∈ s.atOld) (ev : List (Attribution K P)) (x y : Attribution K P)
    (early late : Moment) (dates : late.before early = false)
    (documents : ∀ e, e = x ∨ e = y → e ∈ ev ∧ e.deal = f.proposal.id ∧ e.right = f.claim.id ∧
      e.receipt = id ∧ e.collector = f.claim.creditor ∧ e.beneficiary = f.proposal.move.toParty ∧
      early.before e.knownOn = false)
    (different : x.qualified ≠ y.qualified) : turnover s f ev late = .error .receiptEvidence := by
  apply (turnover_evidence_error_iff ..).mpr
  refine ⟨(id,lot),row,?_⟩
  let reports := ((ev.filter (fun e => e.deal == f.proposal.id && e.right == f.claim.id &&
    e.receipt == id && e.collector == f.claim.creditor && e.beneficiary == f.proposal.move.toParty &&
    !late.before e.knownOn)).map Attribution.qualified).eraseDups
  have observed (e : Attribution K P) (which : e = x ∨ e = y) : e.qualified ∈ reports := by
    obtain ⟨mem,deal,right,origin,old,holder,visible⟩ := documents e which
    apply (PortionPartitionConsistency.mem_eraseDups_iff ..).mpr
    exact List.mem_map.mpr ⟨e,List.mem_filter.mpr ⟨mem,by
      simp [deal,right,origin,old,holder,DatedObservations.le_trans visible dates]⟩,rfl⟩
  have hx := observed x (Or.inl rfl)
  have hy := observed y (Or.inr rfl)
  unfold receiptResult Turnover.addLot
  dsimp only [Prod.fst,Prod.snd]
  generalize heq : (List.map Attribution.qualified _).eraseDups = values
  change reports = values at heq
  cases h : values with
  | nil => simp [heq,h] at hx
  | cons n rest =>
    cases rest with
    | nil => simp [heq,h] at hx hy; exact False.elim (different (hx.trans hy.symm))
    | cons => rfl

private theorem swap_receipts (f : File K P I) (ev : List (Attribution K P)) (t : Moment)
    (x y : K × AtOld) (rest : List (K × AtOld)) :
    sumReceipts f ev t (y :: x :: rest) = sumReceipts f ev t (x :: y :: rest) := by
  cases hx : receiptResult f ev t x with
  | error err =>
    cases receipt_error f ev t x err hx
    cases hy : receiptResult f ev t y with
    | error err => cases receipt_error f ev t y err hy; simp [sumReceipts,hx,hy,bind,Except.bind]
    | ok => simp [sumReceipts,hx,hy,bind,Except.bind]
  | ok =>
    cases hy : receiptResult f ev t y <;> cases sum : sumReceipts f ev t rest <;>
      simp [sumReceipts,hx,hy,sum,bind,Except.bind,pure,Except.pure,combine,Nat.add_left_comm]

theorem move_receipt_to_front (f : File K P I) (ev : List (Attribution K P)) (t : Moment)
    (row : K × AtOld) (before after : List (K × AtOld)) :
    sumReceipts f ev t (before ++ row :: after) = sumReceipts f ev t (row :: (before ++ after)) := by
  induction before with
  | nil => rfl
  | cons x xs ih =>
    simp only [List.cons_append]
    rw [swap_receipts f ev t x row]
    simp only [sumReceipts,ih]

/-- В пересланной партии уменьшаются обе границы до нуля. Остальные партии
добавляются к результату со своими прежними границами и доказательствами. -/
theorem turnover_after_remittances (f : File K P I) (origin : K) (s last : Account K P f.claim.quantity)
    (r : Remittance K) (rs : List (Remittance K)) (lot : AtOld) (known : s.atOld.lookup origin = some lot)
    (unused : s.atAgents.lookup origin = none) (passed : s.finding = .passed)
    (distinct : f.claim.creditor ≠ f.proposal.move.toParty) (run : remit f origin s (r :: rs) = .ok last)
    (ev : List (Attribution K P)) (t : Moment) :
    turnover last f ev t = (do
      let original ← receiptResult f ev t (origin,lot)
      let other ← sumReceipts f ev t (s.atOld.filter (fun row => row.1 != origin))
      return combine (afterPayment (sent (r :: rs)) original) other) := by
  obtain ⟨final,rows⟩ := remitted_rows f origin s last r rs lot known unused passed distinct run
  obtain ⟨_,_,_,updated,located,formula⟩ := same_book f origin s last (r :: rs) lot known unused passed distinct run ev t
  simp [rows,List.lookup] at located
  subst updated
  change receiptResult f ev t (origin,final) = (receiptResult f ev t (origin,lot)).map _ at formula
  rw [turnover_by_receipt,rows,sumReceipts,formula]
  cases receiptResult f ev t (origin,lot) <;> rfl

theorem balance_determined (t : Turnover) (amount : Nat) (ordered : t.least ≤ t.most) :
    (∃ n, (afterPayment amount t).balance = .ok n) ↔ t.least = t.most ∨ t.most ≤ amount := by
  simp only [afterPayment,Turnover.balance]
  split <;> simp_all <;> omega

end Obligations.Audit.RemittanceTurnover
