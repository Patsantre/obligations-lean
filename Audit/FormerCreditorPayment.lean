import Obligations.Consistency
import Obligations.ClaimTransferPayment

namespace Obligations.Audit.FormerCreditorPayment
open ClaimTransfer
open Surety (Moment)

private theorem keeps_length (xs acc : List Bool) :
    acc.length ≤ (List.eraseDups.loop xs acc).length := by
  induction xs generalizing acc with
  | nil => simp [List.eraseDups.loop]
  | cons x xs ih =>
    simp only [List.eraseDups.loop]
    split
    · exact ih acc
    · exact Nat.le_trans (Nat.le_succ _) (ih (x::acc))

private theorem unanimous (xs : List Bool) (x b : Bool) :
    List.eraseDups.loop xs [x] = [b] ↔ x = b ∧ ∀ y ∈ xs, y = b := by
  induction xs with
  | nil => simp [List.eraseDups.loop]
  | cons y ys ih =>
    by_cases same : x = y
    · subst y
      simp only [List.eraseDups.loop,List.elem,beq_self_eq_true,ih,List.mem_cons]
      constructor
      · rintro ⟨eq,tail⟩
        exact ⟨eq,fun z hz => hz.elim (fun h => h.trans eq) (tail z)⟩
      · rintro ⟨eq,all⟩
        exact ⟨eq,fun z hz => all z (.inr hz)⟩
    · have diff := Ne.symm same
      have impossible : List.eraseDups.loop ys [y,x] ≠ [b] := by
        intro h
        have len := keeps_length ys [y,x]
        rw [h] at len
        exact (by decide : ¬ (2 ≤ 1)) len
      have test : (y == x) = false := by cases y <;> cases x <;> simp_all
      simp only [List.eraseDups.loop,List.elem,test,impossible,false_iff]
      rintro ⟨eq,all⟩
      exact diff ((all y (.head _)).trans eq.symm)

theorem consensus_iff (xs : List Bool) (b : Bool) : consistentNotice xs = .ok b ↔
    xs ≠ [] ∧ ∀ y ∈ xs, y = b := by
  cases xs with
  | nil => simp [consistentNotice,List.eraseDups,List.eraseDups.loop]
  | cons x xs =>
    have eq : consistentNotice (x::xs) = .ok b ↔ List.eraseDups.loop xs [x] = [b] := by
      unfold consistentNotice
      change (match List.eraseDups.loop xs [x] with | [v] => Except.ok v | _ => Except.error Issue.noticeEvidence) = _ ↔ _
      cases List.eraseDups.loop xs [x] with
      | nil => simp
      | cons a rest => cases rest <;> simp
    rw [eq,unanimous]
    simp

private def permits (r : NoticeResult) := decide (r.state = .absent) || decide (r.state = .oldAgain)

private theorem permits_iff (rs : List NoticeResult) (b : Bool) :
    consistentNotice (rs.map permits) = .ok b ↔ rs ≠ [] ∧ ∀ r ∈ rs, permits r = b := by
  rw [consensus_iff]
  cases rs <;> simp

private theorem dispute (rs : List NoticeResult) (yes no : NoticeResult)
    (hy : yes ∈ rs) (hn : no ∈ rs) (accept : permits yes = true) (refuse : permits no = false) :
    consistentNotice (rs.map permits) = .error .noticeEvidence := by
  cases h : consistentNotice (rs.map permits) with
  | ok ans =>
    have all := ((permits_iff rs ans).mp h).2
    have contra := (all yes hy).trans (all no hn).symm
    rw [accept,refuse] at contra
    contradiction
  | error err =>
    unfold consistentNotice at h
    split at h <;> cases h
    rfl

variable {K P I : Type} [DecidableEq K] [DecidableEq P] [DecidableEq I]

structure Receipt (f : File K P I) (s : Account K P f.claim.quantity) where
  id : K
  time : Moment
  cash : Nat
  positive : cash ≠ 0
  passed : s.finding = .passed
  former : f.claim.creditor ≠ s.holder
  parties : f.claim.debtor ≠ f.claim.creditor
  holderDistinct : s.holder ≠ f.claim.debtor
  ordinary : s.canStillPayOld = false

private def row {f : File K P I} {s : Account K P f.claim.quantity} (r : Receipt f s) :
    Entry K (Posting K P I) := ⟨f.claim.id,r.id,r.time,
      .payAllocated ⟨f.claim.debtor,f.claim.creditor,f.claim.item,r.cash,false⟩ 0⟩

private def moneyClaim {f : File K P I} {s : Account K P f.claim.quantity} (r : Receipt f s) (b : Bool) :=
  let amount := min s.holderBalance r.cash
  let event : Money.PaymentEvent ⟨s.holderBalance,amount⟩ :=
    if b then .credited (Nat.min_le_left ..) else .proposed
  Money.remainingClaim ⟨f.claim.debtor,s.holder,.perform s.holderBalance⟩ id ⟨s.holderBalance,amount⟩ rfl event

theorem protected_balance {f : File K P I} {s : Account K P f.claim.quantity}
    (r : Receipt f s) (rs : List NoticeResult) (b : Bool)
    (reports : noticeResults f.notices f.proposal r.time f.proofs = .ok rs)
    (nonempty : rs ≠ []) (all : ∀ n ∈ rs, permits n = b) :
    let credited := if b then min s.holderBalance r.cash else 0
    ∃ out, f.post s (row r) = .ok out ∧ out.remaining = s.remaining - credited ∧
      out.retained = s.retained ∧ out.claim f.claim (fun _ n => n) = moneyClaim r b ∧
      out.atOld.lookup r.id = some (if b then {credited := credited}
        else {misdirected := r.cash,possibleAssigned := min s.holderBalance r.cash}) := by
  have post := f.postFormer s r.id r.time r.cash r.positive r.passed r.former r.parties r.ordinary
  have choice := (permits_iff rs b).mpr ⟨nonempty,all⟩
  change consistentNotice (rs.map (fun n => decide (n.state = .absent) || decide (n.state = .oldAgain))) = .ok b at choice
  dsimp only at post ⊢
  simp only [reports,choice,bind,Except.bind,pure,Except.pure] at post
  change f.post s (row r) = _ at post
  cases b <;> simp only [Bool.false_eq_true,if_false,if_true] at post ⊢ <;>
    refine ⟨_,post,?_,?_,?_,?_⟩ <;>
    simp [Account.storeOld,Account.credit,Account.claim,Account.holderBalance,Claim.duty,moneyClaim,
      Money.remainingClaim,Money.PaymentEvent.balance,r.holderDistinct,List.lookup] <;>
    try congr 1 <;> omega

theorem disputed_payment {f : File K P I} {s : Account K P f.claim.quantity}
    (r : Receipt f s) (rs : List NoticeResult) (yes no : NoticeResult)
    (reports : noticeResults f.notices f.proposal r.time f.proofs = .ok rs)
    (hy : yes ∈ rs) (hn : no ∈ rs) (accept : permits yes = true) (refuse : permits no = false) :
    f.post s (row r) = .error .noticeEvidence := by
  have post := f.postFormer s r.id r.time r.cash r.positive r.passed r.former r.parties r.ordinary
  have conflict := dispute rs yes no hy hn accept refuse
  unfold permits at conflict
  simpa only [reports,conflict,bind,Except.bind] using post

/-- Когда прежний кредитор затем передаёт держателю всю относящуюся к долгу
часть поступления, обе установленные оценки уведомления дают один остаток.
Промежуточное состояние и основание зачисления могут различаться. -/
theorem forwarded_principal {f : File K P I} {s : Account K P f.claim.quantity}
    (r : Receipt f s) (forwardId : K) (later : Moment)
    (holder : s.holder = f.proposal.move.toParty) (unused : s.atAgents.lookup r.id = none)
    (reports : List NoticeResult) (b : Bool) (read : noticeResults f.notices f.proposal r.time f.proofs = .ok reports)
    (nonempty : reports ≠ []) (all : ∀ n ∈ reports, permits n = b) :
    let amount := min s.holderBalance r.cash
    let onward : Entry K (Posting K P I) := ⟨f.claim.id,forwardId,later,
      .forward r.id ⟨f.claim.creditor,s.holder,f.claim.item,amount,false⟩⟩
    ((f.post s (row r)).bind (fun mid => f.post mid onward)).map Account.remaining = .ok (s.remaining-amount) := by
  dsimp only
  have post := f.postFormer s r.id r.time r.cash r.positive r.passed r.former r.parties r.ordinary
  have choice := (permits_iff reports b).mpr ⟨nonempty,all⟩
  unfold permits at choice
  dsimp only at post
  simp only [read,choice,bind,Except.bind,pure,Except.pure] at post
  change f.post s (row r) = _ at post
  rw [post]
  have bounded := Nat.min_le_right s.holderBalance r.cash
  change min (s.remaining - s.retained) r.cash ≤ r.cash at bounded
  have old := r.former
  cases b <;> simp [File.post,Posting.selfPayment,old,← holder,r.passed,Finding.passes,
    Account.storeOld,Account.credit,Account.holderBalance,List.lookup,unused,
    bind,Except.bind,Except.map,pure,Except.pure,Nat.not_lt_of_ge bounded,remainingAfterForward]
  omega

structure Remittance (K : Type) where
  id : K
  time : Moment
  amount : Nat

private def send (f : File K P I) (origin : K) (s : Account K P f.claim.quantity) (r : Remittance K) :=
  f.post s ⟨f.claim.id,r.id,r.time,.forward origin
    ⟨f.claim.creditor,f.proposal.move.toParty,f.claim.item,r.amount,false⟩⟩

def remit (f : File K P I) (origin : K) (s : Account K P f.claim.quantity) :
    List (Remittance K) → Except Issue (Account K P f.claim.quantity)
  | [] => .ok s
  | r :: rs => do remit f origin (← send f origin s r) rs

def sent (rs : List (Remittance K)) := rs.foldr (fun r rest => r.amount + rest) 0

private theorem send_eq (f : File K P I) (origin : K) (s : Account K P f.claim.quantity)
    (r : Remittance K) (lot : AtOld) (known : s.atOld.lookup origin = some lot)
    (unused : s.atAgents.lookup origin = none) (passed : s.finding = .passed)
    (distinct : f.claim.creditor ≠ f.proposal.move.toParty) :
    send f origin s r = if r.amount > lot.credited + lot.misdirected then .error .unsupportedRemittance
      else .ok (s.forwardLot origin lot f.proposal.move.toParty (min lot.credited r.amount)
        (r.amount - min lot.credited r.amount)) := by
  simp [send,File.post,Posting.selfPayment,distinct,passed,Finding.passes,unused,known,pure,Except.pure,bind,Except.bind]

private theorem forward_fields (s : Account K P face) (id : K) (lot : AtOld) (who : P) (prior fresh : Nat) :
    let next := s.forwardLot id lot who prior fresh
    next.retained = s.retained ∧ next.holder = s.holder ∧ next.finding = s.finding ∧
    next.atAgents = s.atAgents ∧ next.atOld.lookup id = some (lot.handOver prior fresh) ∧
    next.receivedBy who = s.receivedBy who + (prior + min fresh s.holderBalance) := by
  unfold Account.forwardLot Account.recordReceipt
  split <;> simp_all [Account.storeOld,Account.credit,Account.receivedBy,List.lookup]

private theorem cap_split (cap x y : Nat) :
    min x cap + min y (cap - min x cap) = min (x+y) cap := by omega

private theorem overflow_split (cap x y : Nat) :
    x - min x cap + (y - (cap - min x cap)) = x+y-cap := by omega

private theorem lot_capacity (a b x y : Nat) (fits : x ≤ a+b) :
    (y > a - min a x + (b - (x - min a x))) ↔ x+y > a+b := by omega

/-- Для любого списка последовательных пересылок одной партии отделяем
уже зачтённые деньги от впервые дошедших до держателя. -/
theorem remittance_totals (f : File K P I) (origin : K) (s : Account K P f.claim.quantity)
    (rs : List (Remittance K)) (lot : AtOld) (known : s.atOld.lookup origin = some lot)
    (unused : s.atAgents.lookup origin = none) (passed : s.finding = .passed)
    (distinct : f.claim.creditor ≠ f.proposal.move.toParty) :
    let total := sent rs
    let fresh := min (total - lot.credited) s.holderBalance
    (remit f origin s rs).map (fun last => (last.remaining,last.retained,last.receivedBy f.proposal.move.toParty)) =
      if total > lot.credited + lot.misdirected then .error .unsupportedRemittance else
        .ok (s.remaining - fresh,s.retained,s.receivedBy f.proposal.move.toParty + (min total lot.credited + fresh)) := by
  induction rs generalizing s lot with
  | nil => simp [sent,remit,Except.map,Nat.not_lt_zero]
  | cons r rs ih =>
    let who := f.proposal.move.toParty
    let prior := min lot.credited r.amount
    let fresh := r.amount - prior
    let next := s.forwardLot origin lot who prior fresh
    let rest := lot.handOver prior fresh
    obtain ⟨retained,_,finding,agents,afterLot,received⟩ := forward_fields s origin lot who prior fresh
    have remaining := remainingAfterForward s origin lot who prior fresh
    have qty : sent (r::rs) = r.amount + sent rs := rfl
    simp only [remit,send_eq f origin s r lot known unused passed distinct,qty]
    split
    · simp [bind,Except.bind,Except.map]
      split <;> first | rfl | omega
    · change (remit f origin next rs).map _ = _
      rw [ih next rest afterLot ((congrArg (List.lookup origin) agents).trans unused) (finding.trans passed)]
      change next.remaining = s.remaining - min fresh s.holderBalance at remaining
      change next.receivedBy who = s.receivedBy who + (prior + min fresh s.holderBalance) at received
      have hb : next.holderBalance = s.holderBalance - min fresh s.holderBalance := by
        change next.remaining - next.retained = _
        rw [remaining,retained]
        simp only [Account.holderBalance]
        omega
      change next.retained = s.retained at retained
      change (if sent rs > rest.credited + rest.misdirected then _ else
        Except.ok (next.remaining - min (sent rs - rest.credited) next.holderBalance,next.retained,
          next.receivedBy who + (min (sent rs) rest.credited + min (sent rs - rest.credited) next.holderBalance))) = _
      simp only [remaining,retained,received,hb,rest,AtOld.handOver,prior,fresh,who]
      simp only [prior,fresh,lot_capacity lot.credited lot.misdirected r.amount (sent rs) (by omega)]
      split <;> try rfl
      have credited := cap_split lot.credited r.amount (sent rs)
      have overflow := overflow_split lot.credited r.amount (sent rs)
      let x := r.amount - min r.amount lot.credited
      let y := sent rs - (lot.credited - min r.amount lot.credited)
      have paid := cap_split s.holderBalance x y
      change x + y = _ at overflow
      rw [overflow] at paid
      rw [Nat.min_comm lot.credited r.amount]
      apply congrArg Except.ok
      apply Prod.ext
      · change s.remaining - min x s.holderBalance - min y (s.holderBalance - min x s.holderBalance) = _
        rw [Nat.sub_sub,paid]
      · apply Prod.ext
        · rfl
        · change _ + (min r.amount lot.credited + min x s.holderBalance) +
              (min (sent rs) (lot.credited - min r.amount lot.credited) + min y (s.holderBalance - min x s.holderBalance)) = _
          simp only [Prod.snd]
          rw [← credited,← paid]
          ac_rfl

/-- Фактическая запись по исходному поступлению после успешной серии
пересылок. Размер квалифицированной части задаётся отдельно. -/
theorem remitted_lot (f : File K P I) (origin : K) (s last : Account K P f.claim.quantity)
    (rs : List (Remittance K)) (lot : AtOld) (known : s.atOld.lookup origin = some lot)
    (unused : s.atAgents.lookup origin = none) (passed : s.finding = .passed)
    (distinct : f.claim.creditor ≠ f.proposal.move.toParty) (run : remit f origin s rs = .ok last) :
    ∃ final, last.atOld.lookup origin = some final ∧ final.possibleAssigned = lot.possibleAssigned ∧
      final.forwarded = lot.forwarded + sent rs ∧
      ∀ rule classified, final.owed rule classified = lot.owed rule classified - sent rs := by
  induction rs generalizing s lot with
  | nil =>
    cases run
    exact ⟨lot,known,rfl,by simp [sent],fun _ _ => by simp [sent]⟩
  | cons r rs ih =>
    simp only [remit,send_eq f origin s r lot known unused passed distinct] at run
    split at run
    · contradiction
    · let prior := min lot.credited r.amount
      let fresh := r.amount - prior
      let next := s.forwardLot origin lot f.proposal.move.toParty prior fresh
      have total : prior + fresh = r.amount := by
        have h : prior ≤ r.amount := Nat.min_le_right ..
        dsimp only [fresh]; omega
      obtain ⟨_,_,finding,agents,afterLot,_⟩ := forward_fields s origin lot f.proposal.move.toParty prior fresh
      obtain ⟨final,found,bound,handed,owed⟩ := ih next (lot.handOver prior fresh) afterLot
        ((congrArg (List.lookup origin) agents).trans unused) (finding.trans passed) run
      refine ⟨final,found,bound,?_,?_⟩
      · change final.forwarded = lot.forwarded + (r.amount + sent rs)
        simp only [AtOld.handOver,AtOld.forwarded] at handed ⊢
        omega
      · intro rule q
        change final.owed rule q = lot.owed rule q - (r.amount + sent rs)
        rw [owed,AtOld.owedAfterHandover _ _ _ _ _ (Nat.min_le_left ..),total,Nat.sub_sub]

/-- Если других поступлений у прежнего кредитора не было, полный журнал
взаиморасчётов после пересылок содержит ту же единственную партию. -/
theorem single_remitted_lot (f : File K P I) (origin : K) (s last : Account K P f.claim.quantity)
    (rs : List (Remittance K)) (lot : AtOld) (rows : s.atOld = [(origin,lot)])
    (unused : s.atAgents.lookup origin = none) (passed : s.finding = .passed)
    (distinct : f.claim.creditor ≠ f.proposal.move.toParty) (run : remit f origin s rs = .ok last) :
    ∃ final, last.atOld = [(origin,final)] := by
  induction rs generalizing s lot with
  | nil => cases run; exact ⟨lot,rows⟩
  | cons r rs ih =>
    have known : s.atOld.lookup origin = some lot := by simp [rows,List.lookup]
    simp only [remit,send_eq f origin s r lot known unused passed distinct] at run
    split at run
    · contradiction
    · let prior := min lot.credited r.amount
      let fresh := r.amount - prior
      let next := s.forwardLot origin lot f.proposal.move.toParty prior fresh
      obtain ⟨_,_,finding,agents,_,_⟩ := forward_fields s origin lot f.proposal.move.toParty prior fresh
      apply ih next (lot.handOver prior fresh) _ ((congrArg (List.lookup origin) agents).trans unused)
        (finding.trans passed) run
      change (s.forwardLot origin lot f.proposal.move.toParty prior fresh).atOld = _
      unfold Account.forwardLot Account.recordReceipt
      split <;> simp [Account.storeOld,Account.credit,rows,List.filter]

private theorem filter_twice (p : α → Bool) (xs : List α) :
    (xs.filter p).filter p = xs.filter p := by
  induction xs with
  | nil => rfl
  | cons x xs ih => cases h : p x <;> simp [List.filter,h,ih]

/-- Любая успешная серия пересылок сохраняет все остальные записи и их порядок. -/
theorem other_receipts_unchanged (f : File K P I) (origin : K) (s last : Account K P f.claim.quantity)
    (rs : List (Remittance K)) (lot : AtOld) (known : s.atOld.lookup origin = some lot)
    (unused : s.atAgents.lookup origin = none) (passed : s.finding = .passed)
    (distinct : f.claim.creditor ≠ f.proposal.move.toParty) (run : remit f origin s rs = .ok last) :
    last.atOld.filter (fun row => row.1 != origin) = s.atOld.filter (fun row => row.1 != origin) := by
  induction rs generalizing s lot with
  | nil => cases run; rfl
  | cons r rs ih =>
    simp only [remit,send_eq f origin s r lot known unused passed distinct] at run
    split at run
    · contradiction
    · let prior := min lot.credited r.amount
      let fresh := r.amount - prior
      let next := s.forwardLot origin lot f.proposal.move.toParty prior fresh
      obtain ⟨_,_,finding,agents,located,_⟩ := forward_fields s origin lot f.proposal.move.toParty prior fresh
      rw [ih next (lot.handOver prior fresh) located ((congrArg (List.lookup origin) agents).trans unused)
        (finding.trans passed) run]
      dsimp only [next]
      unfold Account.forwardLot Account.recordReceipt
      split <;> simp [Account.storeOld,Account.credit,List.filter,filter_twice]

theorem remitted_rows (f : File K P I) (origin : K) (s last : Account K P f.claim.quantity)
    (r : Remittance K) (rs : List (Remittance K)) (lot : AtOld) (known : s.atOld.lookup origin = some lot)
    (unused : s.atAgents.lookup origin = none) (passed : s.finding = .passed)
    (distinct : f.claim.creditor ≠ f.proposal.move.toParty) (run : remit f origin s (r :: rs) = .ok last) :
    ∃ final, last.atOld = (origin,final) :: s.atOld.filter (fun row => row.1 != origin) := by
  induction rs generalizing r s lot with
  | nil =>
    simp only [remit,send_eq f origin s r lot known unused passed distinct] at run
    split at run
    · contradiction
    · simp [bind,Except.bind,pure,Except.pure] at run
      subst last
      exact ⟨_,by unfold Account.forwardLot Account.recordReceipt; split <;> rfl⟩
  | cons r' rs ih =>
    have step := run
    simp only [remit,send_eq f origin s r lot known unused passed distinct] at step
    split at step
    · contradiction
    · let prior := min lot.credited r.amount
      let fresh := r.amount - prior
      let next := s.forwardLot origin lot f.proposal.move.toParty prior fresh
      obtain ⟨_,_,finding,agents,located,_⟩ := forward_fields s origin lot f.proposal.move.toParty prior fresh
      obtain ⟨final,rows⟩ := ih next r' (lot.handOver prior fresh) located
        ((congrArg (List.lookup origin) agents).trans unused) (finding.trans passed) step
      refine ⟨final,rows.trans ?_⟩
      dsimp only [next]
      unfold Account.forwardLot Account.recordReceipt
      split <;> simp [Account.storeOld,Account.credit,List.filter,filter_twice]

theorem repartition_remittances (f : File K P I) (origin : K) (s : Account K P f.claim.quantity)
    (xs ys : List (Remittance K)) (same : sent xs = sent ys) (lot : AtOld)
    (known : s.atOld.lookup origin = some lot) (unused : s.atAgents.lookup origin = none)
    (passed : s.finding = .passed) (distinct : f.claim.creditor ≠ f.proposal.move.toParty) :
    let read := fun (last : Account K P f.claim.quantity) =>
      (last.remaining,last.retained,last.receivedBy f.proposal.move.toParty)
    (remit f origin s xs).map read = (remit f origin s ys).map read := by
  dsimp only
  rw [remittance_totals f origin s xs lot known unused passed distinct,
      remittance_totals f origin s ys lot known unused passed distinct,same]

theorem remittance_succeeds_iff (f : File K P I) (origin : K) (s : Account K P f.claim.quantity)
    (rs : List (Remittance K)) (lot : AtOld) (known : s.atOld.lookup origin = some lot)
    (unused : s.atAgents.lookup origin = none) (passed : s.finding = .passed)
    (distinct : f.claim.creditor ≠ f.proposal.move.toParty) :
    (∃ last, remit f origin s rs = .ok last) ↔ sent rs ≤ lot.credited + lot.misdirected := by
  have formula := remittance_totals f origin s rs lot known unused passed distinct
  dsimp only at formula
  cases run : remit f origin s rs with
  | error err =>
    rw [run] at formula
    simp only [Except.map] at formula
    split at formula <;> simp_all
  | ok last =>
    rw [run] at formula
    simp only [Except.map] at formula
    split at formula <;> simp_all

/-- В двух установленных вариантах защиты частичные пересылки оставляют
разницу в основном долге ровно на ещё не пересланную зачётную часть. -/
theorem forwarded_in_parts {f : File K P I} {s : Account K P f.claim.quantity}
    (r : Receipt f s) (rs : List (Remittance K)) (within : sent rs ≤ min s.holderBalance r.cash)
    (holder : s.holder = f.proposal.move.toParty) (unused : s.atAgents.lookup r.id = none)
    (reports : List NoticeResult) (b : Bool) (read : noticeResults f.notices f.proposal r.time f.proofs = .ok reports)
    (nonempty : reports ≠ []) (all : ∀ n ∈ reports, permits n = b) :
    ((f.post s (row r)).bind (fun mid => remit f r.id mid rs)).map
        (fun last => (last.remaining,last.retained,last.receivedBy f.proposal.move.toParty)) =
      .ok (s.remaining - (if b then min s.holderBalance r.cash else sent rs),s.retained,
        s.receivedBy f.proposal.move.toParty + sent rs) := by
  have post := f.postFormer s r.id r.time r.cash r.positive r.passed r.former r.parties r.ordinary
  have choice := (permits_iff reports b).mpr ⟨nonempty,all⟩
  unfold permits at choice
  dsimp only at post
  simp only [read,choice,bind,Except.bind,pure,Except.pure] at post
  change f.post s (row r) = _ at post
  rw [post]
  have diff := holder ▸ r.former
  have cap : sent rs ≤ s.holderBalance := Nat.le_trans within (Nat.min_le_left ..)
  have cash : sent rs ≤ r.cash := Nat.le_trans within (Nat.min_le_right ..)
  cases b <;> simp only [if_true,Bool.false_eq_true,if_false,Except.bind]
  · rw [remittance_totals f r.id (s.storeOld r.id {misdirected := r.cash,possibleAssigned := min s.holderBalance r.cash}) rs {misdirected := r.cash,possibleAssigned := min s.holderBalance r.cash} (by simp [Account.storeOld,List.lookup]) unused r.passed diff]
    simp [Account.storeOld,Account.receivedBy,Account.holderBalance] at cap ⊢
    simp [Nat.not_lt_of_ge cash,Nat.min_eq_left cap]
  · rw [remittance_totals f r.id ((s.credit r.cash).storeOld r.id {credited := min s.holderBalance r.cash}) rs {credited := min s.holderBalance r.cash} (by simp [Account.storeOld,List.lookup]) unused r.passed diff]
    simp [Account.storeOld,Account.credit,Account.receivedBy,Nat.not_lt_of_ge within,
      Nat.sub_eq_zero_of_le within,Nat.min_eq_left within]

theorem balance_difference (remaining retained cash forwarded : Nat)
    (within : forwarded ≤ min (remaining-retained) cash) :
    (remaining-forwarded) - (remaining-min (remaining-retained) cash) =
      min (remaining-retained) cash - forwarded := by omega

open Consistency

structure History (K P I : Type) [DecidableEq K] [DecidableEq P] [DecidableEq I] where
  file : File K P I
  before : Account K P file.claim.quantity
  receipt : Receipt file before

inductive Finding (P : Type) where
  | principal (n : Nat)
  | retained (n : Nat)
  | holderClaim (claim : Option (Obligation P Nat))

/-- Срез после выбранного платежа. Режим уведомления определяется по
доказательствам на момент передачи денег. -/
def model (K P I : Type) [DecidableEq K] [DecidableEq P] [DecidableEq I] :
    Model (History K P I) Unit Unit Unit (Finding P) (Nat × Nat × Option (Obligation P Nat)) where
  admissible a :=
    let h := a.history
    a.knownThrough.before a.cut = false ∧ a.cut = h.receipt.time ∧
      ∃ rs b, noticeResults h.file.notices h.file.proposal h.receipt.time h.file.proofs = .ok rs ∧
        rs ≠ [] ∧ ∀ n ∈ rs, permits n = b
  possible a o :=
    let h := a.history
    ∃ b rs, noticeResults h.file.notices h.file.proposal h.receipt.time h.file.proofs = .ok rs ∧
      consistentNotice (rs.map permits) = .ok b ∧
      o = (h.before.remaining - (if b then min h.before.holderBalance h.receipt.cash else 0),
        h.before.retained,moneyClaim h.receipt b)
  derives a _ _ finding :=
    let h := a.history
    ∃ out, h.file.post h.before (row h.receipt) = .ok out ∧ match finding with
      | .principal n => n = out.remaining
      | .retained n => n = out.retained
      | .holderClaim v => v = out.claim h.file.claim (fun _ n => n)
  satisfies o _ finding := match finding with
    | .principal n => n = o.1
    | .retained n => n = o.2.1
    | .holderClaim v => v = o.2.2
  gap a _ := ∃ rs yes no, noticeResults a.history.file.notices a.history.file.proposal
    a.history.receipt.time a.history.file.proofs = .ok rs ∧ yes ∈ rs ∧ no ∈ rs ∧
    permits yes = true ∧ permits no = false

theorem former_payment_joint : JointlyRealizable (model K P I) := by
  intro a ⟨_,_,rs,b,reports,nonempty,agree⟩
  let h := a.history
  obtain ⟨out,posted,principal,retained,claim,_⟩ := protected_balance h.receipt rs b reports nonempty agree
  refine ⟨_,⟨b,rs,reports,(permits_iff rs b).mpr ⟨nonempty,agree⟩,rfl⟩,?_⟩
  intro _ _ f ⟨account,run,law⟩
  cases Except.ok.inj (run.symm.trans posted)
  cases f with
  | principal _ => exact law.trans principal
  | retained _ => exact law.trans retained
  | holderClaim _ => exact law.trans claim

theorem gap_requires_evidence (a : Assessment (History K P I) Unit) (gap : (model K P I).gap a ()) :
    a.history.file.post a.history.before (row a.history.receipt) = .error .noticeEvidence := by
  obtain ⟨rs,y,n,reports,hy,hn,accept,refuse⟩ := gap
  exact disputed_payment _ rs y n reports hy hn accept refuse

end Obligations.Audit.FormerCreditorPayment
