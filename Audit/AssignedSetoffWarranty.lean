import Audit.NoticeBoundarySearch
import Audit.IndividualThingConsistency
import Obligations.AssignmentWarrantyRemedies
import Obligations.AssignmentSettlementExamples

namespace Obligations.Audit.AssignedSetoffWarranty
open Surety (Moment)
open AssignedSetoff ClaimTransfer

/-- Проведённая сумма и проверка по договору уступки используют одну книгу.
Установление причинной связи и дата её подтверждения задаются в деле отдельно. -/
noncomputable def reviewPosting [DecidableEq P] [DecidableEq I] (c : Case P) (n : Setoff.Notice P)
    (basis : Basis P) (w : Warranty.Case String P I) (caused : Bool) (proved cut known : Moment)
    (ledger : Setoff.Result P) : Nat × Option (Warranty.Evidence String) × Except Warranty.Problem (Warranty.Review String) :=
  let fact := postedObjectionEvidence ledger n basis c.chain.base.claim.creditor c.chain.base.proposal.id w caused proved
  let file : Warranty.Case String P I := {w with facts := w.facts ++ fact.toList}
  (ledger.applied n.id, fact, file.review cut known)

theorem assessed_review [DecidableEq P] [DecidableEq I] (c : Case P) (other : Discharge.Book String P)
    (n : Setoff.Notice P) (basis : Basis P) (r : Reading) (awareness) (scope) (result : Result P)
    (run : assess c other basis n r awareness scope = .ok (some result))
    (w : Warranty.Case String P I) (caused : Bool) (proved cut known : Moment) :
    reviewPosting c n basis w caused proved cut known result.ledger =
      (result.applied, result.objectionEvidence w caused proved,
        ({w with facts := w.facts ++ (result.objectionEvidence w caused proved).toList} : Warranty.Case String P I).review cut known) := by
  obtain ⟨_,_,_,_,hn,hb,hc,hd,_⟩ := assessed_account c other basis n r awareness scope result run
  simp [reviewPosting,Result.applied,Result.objectionEvidence,hn,hb,hc,hd]

/-- Точная совместная область результатов зачёта и последующей проверки
ответственности при заданных исходах возражений. Ошибки двух проверок различимы. -/
theorem joint_exact [DecidableEq P] [DecidableEq I] (c : Case P) (record : Defences.Record String P)
    (book : Discharge.Book String P) (holder : P) (unchanged : Setoff.Result P) (asked assigned : Subsidiary.Portion)
    (r : Reading) (n : Setoff.Notice P) (d : Discharge.Duty String P) (basis : Basis P) (cut : Moment)
    (docs : List Moment × List Moment) (read : Defences.originalNoticeWindows c.chain cut record = .ok docs)
    (kept lost : List Moment) (w : Warranty.Case String P I) (caused : Bool) (proved reviewDate known : Moment)
    (result : Except AssignedSetoff.Issue (Nat × Option (Warranty.Evidence String) × Except Warranty.Problem (Warranty.Review String))) :
    let review := reviewPosting c n basis w caused proved reviewDate known
    let ledgers := NoticeBoundarySearch.postings book holder unchanged asked assigned r n d basis.arisen cut
      docs.1 docs.2 kept lost
    result ∈ ledgers.map (fun entry => entry.map review) ↔
      ∃ evidence xs, Defences.originalNoticeWindows c.chain cut record = .ok evidence ∧
        DefenceNoticeWindows.Deliveries cut evidence.2 xs ∧ DefenceNoticeWindows.Matches evidence.1 kept lost xs ∧
        (postAtBoundary book holder unchanged asked assigned r n d basis.arisen cut
          (Defences.firstNotice (evidence.1 ++ xs))).map review = result := by
  dsimp only
  constructor
  · intro member
    obtain ⟨entry,h,rfl⟩ := List.mem_map.mp member
    obtain ⟨xs,hit,valid,eq⟩ := (NoticeBoundarySearch.postings_exact book holder unchanged asked assigned r n d basis.arisen cut docs.1 docs.2 kept lost _).mp h
    exact ⟨docs,xs,read,hit,valid,by rw [eq]⟩
  · rintro ⟨evidence,xs,same,hit,valid,rfl⟩
    rw [read] at same
    cases same
    exact List.mem_map.mpr ⟨_,(NoticeBoundarySearch.postings_exact book holder unchanged asked assigned r n d basis.arisen cut docs.1 docs.2 kept lost _).mpr ⟨xs,hit,valid,rfl⟩,rfl⟩

/-- К зачету присоединяются отдельно установленные оценка потери,
дополнительные расходы и сведения о возврате цены. -/
noncomputable def recoveryPosting [DecidableEq P] [DecidableEq I] (c : Case P) (n : Setoff.Notice P)
    (basis : Basis P) (w : Warranty.Case String P I) (remedies : Warranty.Remedies String P I)
    (caused : Bool) (proved cut known : Moment) (ledger : Setoff.Result P) :
    Nat × Except Warranty.Problem (Warranty.Recovery I) :=
  let fact := postedObjectionEvidence ledger n basis c.chain.base.claim.creditor c.chain.base.proposal.id w caused proved
  let file : Warranty.Case String P I := {w with facts := w.facts ++ fact.toList}
  (ledger.applied n.id,file.recovery remedies cut known)

theorem recovery_exact [DecidableEq P] [DecidableEq I] (c : Case P)
    (book : Discharge.Book String P) (holder : P) (unchanged : Setoff.Result P) (asked assigned : Subsidiary.Portion)
    (r : Reading) (n : Setoff.Notice P) (d : Discharge.Duty String P) (basis : Basis P) (cut : Moment)
    (fixed starts kept lost : List Moment) (w : Warranty.Case String P I) (remedies : Warranty.Remedies String P I)
    (caused : Bool) (proved reviewDate known : Moment)
    (out : Except AssignedSetoff.Issue (Nat × Except Warranty.Problem (Warranty.Recovery I))) :
    let recover := recoveryPosting c n basis w remedies caused proved reviewDate known
    let ledgers := NoticeBoundarySearch.postings book holder unchanged asked assigned r n d basis.arisen cut
      fixed starts kept lost
    out ∈ ledgers.map (fun entry => entry.map recover) ↔
      ∃ xs, DefenceNoticeWindows.Deliveries cut starts xs ∧ DefenceNoticeWindows.Matches fixed kept lost xs ∧
        (postAtBoundary book holder unchanged asked assigned r n d basis.arisen cut
          (Defences.firstNotice (fixed ++ xs))).map recover = out := by
  dsimp only
  constructor
  · intro member
    obtain ⟨entry,h,rfl⟩ := List.mem_map.mp member
    obtain ⟨xs,hit,valid,eq⟩ := (NoticeBoundarySearch.postings_exact book holder unchanged asked assigned r n d
      basis.arisen cut fixed starts kept lost entry).mp h
    exact ⟨xs,hit,valid,by rw [eq]⟩
  · rintro ⟨xs,hit,valid,rfl⟩
    exact List.mem_map.mpr ⟨_,(NoticeBoundarySearch.postings_exact book holder unchanged asked assigned r n d
      basis.arisen cut fixed starts kept lost _).mpr ⟨xs,hit,valid,rfl⟩,rfl⟩

/-- Когда проверка не установила нарушений по делу, нулевой остаток
совместим с журналом в точности при отсутствии положительной выплаты,
отнесённой к данному праву на срезе. -/
theorem zero_recovery_exact [DecidableEq K] [DecidableEq P] [DecidableEq I]
    (w : Warranty.Case K P I) (d : Warranty.Remedies K P I) (cut known : Moment)
    (report : Warranty.Review K) (checked : w.review cut known = .ok report) (clear : report.breaches = [])
    (deal : d.deal = w.deal) (version : d.version = w.version) (right : d.right = w.right)
    (seller : d.seller = w.book.contract.assignor) (buyer : d.buyer = w.book.contract.assignee) :
    w.recovery d cut known = .ok ⟨w.book.contract.basis.unit,0,d.currency,0⟩ ↔
      ∀ row ∈ (d.visibleRestorations known), row.right = w.right → cut.before row.time = false → row.event.units = 0 := by
  cases h : (d.visibleRestorations known).any (fun row => row.right == w.right && !cut.before row.time && row.event.units != 0) with
  | false =>
    have none : ¬ ∃ row ∈ (d.visibleRestorations known), (row.right == w.right && !cut.before row.time && row.event.units != 0) = true := by
      rw [← List.any_eq_true,h]; decide
    simp [Warranty.Case.recovery,deal,version,right,seller,buyer,checked,clear,h,List.isEmpty,
      pure,Except.pure,bind,Except.bind]
    intro row member same visible
    apply Classical.byContradiction
    intro nonzero
    exact none ⟨row,member,by simp [same,visible,nonzero]⟩
  | true =>
    obtain ⟨row,member,fact⟩ := List.any_eq_true.mp h
    simp [Warranty.Case.recovery,deal,version,right,seller,buyer,checked,clear,h,List.isEmpty,
      pure,Except.pure,bind,Except.bind,throw,MonadExceptOf.throw]
    simp at fact
    exact ⟨row,member,fact.1.1,fact.1.2,fact.2⟩

/-- Любая перестановка принятых строк сохраняет возможность получить
каждый конкретный успешный остаток при распределении возврата. -/
theorem reordered_refund [DecidableEq I] {xs ys : List (Warranty.Loss K I)}
    (perm : IndividualThingConsistency.Reordering xs ys) (unit : Option I) (gross left : Nat) :
    xs.foldlM (fun available x => x.allocateRefund unit available) gross = .ok left ↔
      ys.foldlM (fun available x => x.allocateRefund unit available) gross = .ok left := by
  have invariant : (∀ x, x ∈ xs ↔ x ∈ ys) ∧
      xs.foldr (fun x n => x.includedInRefund+n) 0 = ys.foldr (fun x n => x.includedInRefund+n) 0 := by
    induction perm with
    | refl => exact ⟨fun _ => Iff.rfl,rfl⟩
    | cons x _ ih => exact ⟨fun y => by simp only [List.mem_cons,ih.1],by simp [List.foldr,ih.2]⟩
    | swap x y rest => exact ⟨fun z => by simp [List.mem_cons,or_left_comm],by simp [List.foldr,Nat.add_left_comm]⟩
    | trans _ _ a b => exact ⟨fun x => (a.1 x).trans (b.1 x),a.2.trans b.2⟩
  simp only [Warranty.Loss.allocated_exact,invariant.1,invariant.2]

/-- Начисления до выплат по двум статьям совпадают с суммой всех
дополнительных расходов и той части возврата, которая их не покрывает. -/
theorem refund_and_additional_loss [DecidableEq I] (xs : List (Warranty.Loss K I))
    (unit : Option I) (gross left : Nat)
    (ok : xs.foldlM (fun available x => x.allocateRefund unit available) gross = .ok left) :
    gross + xs.foldr (fun x n => x.increment+n) 0 =
      left + xs.foldr (fun x n => (x.actual-x.withoutBreach)+n) 0 := by
  induction xs generalizing gross with
  | nil => cases ok; rfl
  | cons x xs ih =>
    cases h : x.allocateRefund unit gross with
    | error => simp [List.foldlM,h,bind,Except.bind] at ok
    | ok next =>
      obtain ⟨bound,_,used⟩ := (x.allocateRefund_exact unit gross next).mp h
      have tail := ih next (by simpa [List.foldlM,h,bind,Except.bind] using ok)
      simp only [List.foldr]
      have step : x.increment + x.includedInRefund = x.actual-x.withoutBreach := by
        unfold Warranty.Loss.increment
        omega
      omega

private theorem other_paid [DecidableEq K] (paid : List (K × Nat)) (id other : K) (total : Nat) (diff : id ≠ other) :
    (((id,total) :: paid.filter (fun row => row.1 != id)).lookup other) = paid.lookup other := by
  have filtered : (paid.filter (fun row => row.1 != id)).lookup other = paid.lookup other := by
    induction paid with
    | nil => rfl
    | cons pair rows ih =>
      obtain ⟨k,v⟩ := pair
      by_cases first : k = id
      · subst k
        simp [List.filter,diff,Ne.symm diff,List.lookup,ih]
        split <;> simp_all
      · simp [List.filter,first,List.lookup,ih]
        split <;> simp_all [List.lookup]
  simp [List.lookup,diff,Ne.symm diff,filtered]
  split <;> simp_all

/-- Платёж по одной статье уменьшает весь остаток убытков ровно на свою
сумму, когда эта статья индивидуализирована в списке начислений. -/
theorem credit_loss_balance [DecidableEq K] (pre rest : List (K × (Moment × Nat)))
    (id : K) (incurred atTime : Moment) (amount units : Nat) (paid next : List (K × Nat))
    (distinctPre : ∀ row ∈ pre, id ≠ row.1) (distinctRest : ∀ row ∈ rest, id ≠ row.1)
    (posted : Warranty.creditLoss (pre ++ (id,(incurred,amount)) :: rest) paid id atTime units = .ok next) :
    Warranty.lossBalance (pre ++ (id,(incurred,amount)) :: rest) next + units =
      Warranty.lossBalance (pre ++ (id,(incurred,amount)) :: rest) paid := by
  let total := (paid.lookup id).getD 0 + units
  let updated := (id,total) :: paid.filter (fun row => row.1 != id)
  have lookup : (pre ++ (id,(incurred,amount)) :: rest).lookup id = some (incurred,amount) := by
    clear posted
    induction pre with
    | nil => simp [List.lookup]
    | cons row pre ih =>
      obtain ⟨k,v⟩ := row
      have ne := distinctPre (k,v) (.head _)
      have different : (id == k) = false := (beq_eq_false_iff_ne _ _).mpr ne
      simpa only [List.cons_append,List.lookup,different] using ih (fun x hx => distinctPre x (.tail _ hx))
  simp only [Warranty.creditLoss,lookup,pure,Except.pure,bind,Except.bind] at posted
  split at posted
  · contradiction
  next pass =>
    cases posted
    have cap : total ≤ amount := by simp at pass; exact pass.2
    have sum (xs : List (K × (Moment × Nat))) (others : ∀ row ∈ xs, id ≠ row.1) :
        Warranty.lossBalance xs updated = Warranty.lossBalance xs paid := by
      induction xs with
      | nil => rfl
      | cons x xs ih =>
        have tail := ih (fun row h => others row (.tail _ h))
        change (_ - _ + Warranty.lossBalance xs updated) = (_ - _ + Warranty.lossBalance xs paid)
        rw [tail,show updated.lookup x.1 = paid.lookup x.1 from other_paid paid id x.1 total (others x (.head _))]
    change Warranty.lossBalance _ updated + units = _
    clear lookup
    induction pre with
    | nil =>
      change (amount-(updated.lookup id).getD 0 + Warranty.lossBalance rest updated) + units =
        amount-(paid.lookup id).getD 0 + Warranty.lossBalance rest paid
      rw [sum rest distinctRest]
      simp [updated,List.lookup,total] at cap ⊢
      omega
    | cons row pre ih =>
      have tail := ih (fun x hx => distinctPre x (.tail _ hx))
      change (_ - _ + Warranty.lossBalance _ updated) + units = _ - _ + Warranty.lossBalance _ paid
      rw [show updated.lookup row.1 = paid.lookup row.1 from other_paid paid id row.1 total (distinctPre row (.head _))]
      rw [Nat.add_assoc]
      exact congrArg (fun x => row.2.2-(paid.lookup row.1).getD 0 + x) tail

private def byHead (row : Entry K (Warranty.Restored K P I)) : Nat × Nat :=
  match row.event.head with
  | .price => (row.event.units,0)
  | .damage _ => (0,row.event.units)

/-- Суммы выплат в одном журнале указываются отдельно по цене и убыткам. -/
def paymentTotals (rows : List (Entry K (Warranty.Restored K P I))) : Nat × Nat :=
  rows.foldr (fun row sums => ((byHead row).1+sums.1,(byHead row).2+sums.2)) (0,0)

theorem restoration_series [DecidableEq K] [DecidableEq P] [DecidableEq I]
    (seller buyer : P) (currency : I) (priceItem : Option I) (onset : Option Moment)
    (losses : List (K × (Moment × Nat)))
    (individual : ∀ id t n, losses.lookup id = some (t,n) →
      ∃ pre rest, losses = pre ++ (id,(t,n)) :: rest ∧ (∀ row ∈ pre, id ≠ row.1) ∧ (∀ row ∈ rest, id ≠ row.1))
    (rows : List (Entry K (Warranty.Restored K P I))) (initial final : Nat × List (K × Nat))
    (posted : rows.foldlM (Warranty.postRestoration seller buyer currency priceItem onset losses) initial = .ok final) :
    final.1 = initial.1+(paymentTotals rows).1 ∧
      Warranty.lossBalance losses final.2 + (paymentTotals rows).2 = Warranty.lossBalance losses initial.2 := by
  induction rows generalizing initial with
  | nil => cases posted; simp [paymentTotals,List.foldr]
  | cons row rest ih =>
    cases h : Warranty.postRestoration seller buyer currency priceItem onset losses initial row with
    | error err => simp [List.foldlM,h,bind,Except.bind] at posted
    | ok next =>
      obtain ⟨price,damage⟩ := ih next (by simpa [List.foldlM,h,bind,Except.bind] using posted)
      change final.1 = initial.1+((byHead row).1+(paymentTotals rest).1) ∧
        Warranty.lossBalance losses final.2 + ((byHead row).2+(paymentTotals rest).2) = _
      cases head : row.event.head with
      | price =>
        simp only [Warranty.postRestoration,head,pure,Except.pure,bind,Except.bind] at h
        split at h <;> try contradiction
        split at h <;> try contradiction
        cases h
        simp [byHead,head] at price damage ⊢
        exact ⟨by omega,damage⟩
      | damage id =>
        cases paid : Warranty.creditLoss losses initial.2 id row.time row.event.units with
        | error err =>
          simp only [Warranty.postRestoration,head,paid,pure,Except.pure,bind,Except.bind] at h
          split at h <;> try contradiction
          split at h <;> contradiction
        | ok ledger =>
          simp only [Warranty.postRestoration,head,paid,pure,Except.pure,bind,Except.bind] at h
          split at h <;> try contradiction
          split at h <;> try contradiction
          cases h
          cases found : losses.lookup id with
          | none => simp [Warranty.creditLoss,found,throw,MonadExceptOf.throw] at paid
          | some v =>
            obtain ⟨t,n⟩ := v
            obtain ⟨pre,suffix,eq,left,right⟩ := individual id t n found
            have step := credit_loss_balance pre suffix id t row.time n row.event.units initial.2 ledger left right
              (eq ▸ paid)
            rw [← eq] at step
            simp [byHead,head] at price damage ⊢
            exact ⟨price,by omega⟩

/-- В принятой выписке остаток по каждой статье взыскания вместе с уже
исполненным по этой статье равен первоначальному начислению. -/
theorem recovery_balances [DecidableEq K] [DecidableEq P] [DecidableEq I]
    (seller buyer : P) (currency : I) (priceItem : Option I) (onset : Option Moment)
    (losses : List (K × (Moment × Nat)))
    (individual : ∀ id t n, losses.lookup id = some (t,n) →
      ∃ pre rest, losses = pre ++ (id,(t,n)) :: rest ∧ (∀ row ∈ pre, id ≠ row.1) ∧ (∀ row ∈ rest, id ≠ row.1))
    (rows : List (Entry K (Warranty.Restored K P I))) (final : Nat × List (K × Nat))
    (posted : rows.foldlM (Warranty.postRestoration seller buyer currency priceItem onset losses) (0,[]) = .ok final)
    (gross : Nat) (within : final.1 ≤ gross) :
    (gross-final.1) + (paymentTotals rows).1 = gross ∧
      Warranty.lossBalance losses final.2 + (paymentTotals rows).2 = losses.foldr (fun l n => l.2.2+n) 0 := by
  obtain ⟨price,damage⟩ := restoration_series seller buyer currency priceItem onset losses individual rows _ final posted
  have empty : Warranty.lossBalance losses [] = losses.foldr (fun l n => l.2.2+n) 0 := by
    clear posted individual damage
    induction losses with
    | nil => rfl
    | cons l rest ih =>
      change (l.2.2-0) + Warranty.lossBalance rest [] = l.2.2 + _
      rw [Nat.sub_zero]
      congr 1
  simp at price
  exact ⟨by omega,damage.trans empty⟩

private def damageUnits [DecidableEq K] (row : Entry K (Warranty.Restored K P I)) (id : K) :=
  if row.event.head = .damage id then row.event.units else 0

def paidFor [DecidableEq K] (rows : List (Entry K (Warranty.Restored K P I))) (id : K) :=
  rows.foldr (fun row n => damageUnits row id + n) 0

def validRestoration (seller buyer : P) (currency : I) (priceItem : Option I) (onset : Option Moment)
    [DecidableEq K] (losses : List (K × (Moment × Nat))) (row : Entry K (Warranty.Restored K P I)) : Prop :=
  row.event.payer = seller ∧ row.event.recipient = buyer ∧
  match row.event.head with
  | .price => priceItem = some row.event.item ∧ onset.any (fun t => !row.time.before t) = true
  | .damage id => row.event.item = currency ∧ ∃ t amount, losses.lookup id = some (t,amount) ∧ row.time.before t = false

/-- Допустимость строк и суммарный предел каждой статьи обеспечивают
проведение журнала. По каждому идентификатору вычисляется его собственный итог. -/
theorem admissible_restorations [DecidableEq K] [DecidableEq P] [DecidableEq I]
    (seller buyer : P) (currency : I) (priceItem : Option I) (onset : Option Moment)
    (losses : List (K × (Moment × Nat))) (rows : List (Entry K (Warranty.Restored K P I)))
    (initial : Nat × List (K × Nat))
    (valid : ∀ row ∈ rows, validRestoration seller buyer currency priceItem onset losses row)
    (caps : ∀ id t n, losses.lookup id = some (t,n) → (initial.2.lookup id).getD 0 + paidFor rows id ≤ n) :
    ∃ final, rows.foldlM (Warranty.postRestoration seller buyer currency priceItem onset losses) initial = .ok final ∧
      final.1 = initial.1 + (paymentTotals rows).1 ∧
      ∀ id, (final.2.lookup id).getD 0 = (initial.2.lookup id).getD 0 + paidFor rows id := by
  induction rows generalizing initial with
  | nil => exact ⟨initial,rfl,by simp [paymentTotals,List.foldr],by simp [paidFor,List.foldr]⟩
  | cons row rest ih =>
    obtain ⟨payer,buyerOk,details⟩ := valid row (.head _)
    have step : ∃ next, Warranty.postRestoration seller buyer currency priceItem onset losses initial row = .ok next ∧
        next.1 = initial.1 + (byHead row).1 ∧ ∀ id, (next.2.lookup id).getD 0 =
          (initial.2.lookup id).getD 0 + damageUnits row id := by
      cases head : row.event.head with
      | price =>
        simp only [head] at details
        exact ⟨(initial.1+row.event.units,initial.2),by simp [Warranty.postRestoration,payer,buyerOk,head,details.1,details.2,pure,Except.pure,bind,Except.bind],
          by simp [byHead,head],by simp [damageUnits,head]⟩
      | damage k =>
        simp only [head] at details
        obtain ⟨item,t,n,found,time⟩ := details
        have cap := caps k t n found
        simp [paidFor,List.foldr,damageUnits,head] at cap
        have enough : (initial.2.lookup k).getD 0 + row.event.units ≤ n := by omega
        let amount := (initial.2.lookup k).getD 0 + row.event.units
        let next := (initial.1,(k,amount)::initial.2.filter (fun row => row.1 != k))
        refine ⟨next,?_,by simp [next,head,byHead],?_⟩
        · simp [next,amount,Warranty.postRestoration,Warranty.creditLoss,payer,buyerOk,head,item,found,time,
            Nat.not_lt.mpr enough,pure,Except.pure,bind,Except.bind]
        · intro id
          by_cases eq : k = id
          · subst id; simp [next,List.lookup,amount,damageUnits,head]
          · simp only [next,other_paid _ _ _ _ eq,damageUnits,head,Warranty.Head.damage.injEq,eq,if_false,Nat.add_zero]
    obtain ⟨next,ok,price,damage⟩ := step
    have remaining : ∀ id t n, losses.lookup id = some (t,n) → (next.2.lookup id).getD 0 + paidFor rest id ≤ n := by
      intro id t n found
      rw [damage]
      simpa only [paidFor,List.foldr,Nat.add_assoc] using caps id t n found
    obtain ⟨final,posted,refund,damages⟩ := ih next (fun x hx => valid x (.tail _ hx)) remaining
    refine ⟨final,by simpa [List.foldlM,ok,bind,Except.bind] using posted,?_,?_⟩
    · simpa only [paymentTotals,List.foldr,price,Nat.add_assoc] using refund
    · intro id; simpa only [paidFor,List.foldr,damage,Nat.add_assoc] using damages id

/-- При достаточном общем возврате и лимитах расходов любая перестановка
сверенных документов проходит обе проверки. Результат по каждой статье
определяется суммой назначенных ей платежей в исходной выписке. -/
theorem reordered_restorations [DecidableEq K] [DecidableEq P] [DecidableEq I]
    (seller buyer : P) (currency : I) (priceItem : Option I) (onset : Option Moment)
    (losses : List (K × (Moment × Nat))) (xs ys : List (Entry K (Warranty.Restored K P I)))
    (perm : IndividualThingConsistency.Reordering xs ys) (gross : Nat)
    (valid : ∀ row ∈ xs, validRestoration seller buyer currency priceItem onset losses row)
    (refund : (paymentTotals xs).1 ≤ gross)
    (caps : ∀ id t n, losses.lookup id = some (t,n) → paidFor xs id ≤ n) :
    ∃ final, ys.foldlM (Warranty.postRestoration seller buyer currency priceItem onset losses) (0,[]) = .ok final ∧
      final.1 ≤ gross ∧ gross-final.1 = gross-(paymentTotals xs).1 ∧
      ∀ id, (final.2.lookup id).getD 0 = paidFor xs id := by
  have invariant : (∀ x, x ∈ xs ↔ x ∈ ys) ∧ (paymentTotals xs).1 = (paymentTotals ys).1 ∧
      ∀ id, paidFor xs id = paidFor ys id := by
    clear valid caps refund
    induction perm with
    | refl => exact ⟨fun _ => Iff.rfl,rfl,fun _ => rfl⟩
    | cons row _ ih =>
      refine ⟨fun x => by simp only [List.mem_cons,ih.1],?_,?_⟩
      · change (byHead row).1 + _ = (byHead row).1 + _
        exact congrArg (fun n => (byHead row).1+n) ih.2.1
      · intro id
        exact congrArg (fun n => damageUnits row id + n) (ih.2.2 id)
    | swap x y rest =>
      exact ⟨fun z => by simp [List.mem_cons,or_left_comm],by simp [paymentTotals,List.foldr,Nat.add_left_comm],
        fun _ => by simp [paidFor,List.foldr,Nat.add_left_comm]⟩
    | trans _ _ a b =>
      exact ⟨fun x => (a.1 x).trans (b.1 x),a.2.1.trans b.2.1,fun id => (a.2.2 id).trans (b.2.2 id)⟩
  obtain ⟨final,posted,price,damage⟩ := admissible_restorations seller buyer currency priceItem onset losses ys (0,[])
    (fun x hx => valid x ((invariant.1 x).mpr hx))
    (fun id t n found => by simpa [← invariant.2.2 id] using caps id t n found)
  simp only [Nat.zero_add,← invariant.2.1] at price
  refine ⟨final,posted,price ▸ refund,by rw [price],?_⟩
  intro id
  simpa [← invariant.2.2 id] using damage id

private theorem restoration_step [DecidableEq K] [DecidableEq P] [DecidableEq I]
    (seller buyer : P) (currency : I) (priceItem : Option I) (onset : Option Moment)
    (losses : List (K × (Moment × Nat))) (row : Entry K (Warranty.Restored K P I))
    (initial final : Nat × List (K × Nat))
    (within : ∀ id t n, losses.lookup id = some (t,n) → (initial.2.lookup id).getD 0 ≤ n)
    (ok : Warranty.postRestoration seller buyer currency priceItem onset losses initial row = .ok final) :
    validRestoration seller buyer currency priceItem onset losses row ∧
    final.1 = initial.1 + (byHead row).1 ∧
    (∀ id, (final.2.lookup id).getD 0 = (initial.2.lookup id).getD 0 + damageUnits row id) ∧
    (∀ id t n, losses.lookup id = some (t,n) → (final.2.lookup id).getD 0 ≤ n) := by
  cases bad : (row.event.payer != seller || row.event.recipient != buyer) with
  | true => simp [Warranty.postRestoration,bad,bind,Except.bind,throw,MonadExceptOf.throw] at ok
  | false =>
    have parties := bad
    simp at parties
    cases head : row.event.head with
    | price =>
      cases gate : (priceItem != some row.event.item || !onset.any (fun t => !row.time.before t)) with
      | true => simp [Warranty.postRestoration,bad,head,gate,bind,Except.bind,pure,Except.pure,throw,MonadExceptOf.throw] at ok
      | false =>
        simp [Warranty.postRestoration,bad,head,gate,bind,Except.bind,pure,Except.pure] at ok
        subst final
        simp at gate
        exact ⟨⟨parties.1,parties.2,by simpa [head] using gate⟩,by simp [byHead,head],
          by simp [damageUnits,head],within⟩
    | damage k =>
      cases wrong : row.event.item != currency with
      | true => simp [Warranty.postRestoration,bad,head,wrong,bind,Except.bind,pure,Except.pure,throw,MonadExceptOf.throw] at ok
      | false =>
        cases found : losses.lookup k with
        | none =>
          simp [Warranty.postRestoration,bad,head,wrong,Warranty.creditLoss,found,pure,Except.pure,bind,Except.bind,
            throw,MonadExceptOf.throw] at ok
        | some v =>
          obtain ⟨t,n⟩ := v
          cases fail : (row.time.before t || decide ((initial.2.lookup k).getD 0 + row.event.units > n)) with
          | true =>
            simp [Warranty.postRestoration,bad,head,wrong,Warranty.creditLoss,found,fail,pure,Except.pure,bind,
              Except.bind,throw,MonadExceptOf.throw] at ok
          | false =>
            simp [Warranty.postRestoration,bad,head,wrong,Warranty.creditLoss,found,fail,pure,Except.pure,bind,Except.bind] at ok
            subst final
            simp at wrong fail
            refine ⟨⟨parties.1,parties.2,by simpa only [head] using And.intro wrong (show ∃ a b, losses.lookup k =
              some (a,b) ∧ row.time.before a = false from ⟨t,n,found,fail.1⟩)⟩,by simp [byHead,head],?_,?_⟩
            · intro id
              by_cases eq : k = id
              · subst id; simp [List.lookup,damageUnits,head]
              · simp only [other_paid _ _ _ _ eq,damageUnits,head,Warranty.Head.damage.injEq,eq,if_false,Nat.add_zero]
            · intro id stamp cap matchId
              by_cases eq : k = id
              · subst id
                rw [found] at matchId
                cases matchId
                simpa [List.lookup] using fail.2
              · rw [other_paid _ _ _ _ eq]
                exact within _ _ _ matchId

theorem restorations_exact [DecidableEq K] [DecidableEq P] [DecidableEq I]
    (seller buyer : P) (currency : I) (priceItem : Option I) (onset : Option Moment)
    (losses : List (K × (Moment × Nat))) (rows : List (Entry K (Warranty.Restored K P I))) (gross : Nat) :
    (∃ final, rows.foldlM (Warranty.postRestoration seller buyer currency priceItem onset losses) (0,[]) = .ok final ∧
      final.1 ≤ gross) ↔
      (∀ row ∈ rows, validRestoration seller buyer currency priceItem onset losses row) ∧
      (paymentTotals rows).1 ≤ gross ∧ (∀ id t n, losses.lookup id = some (t,n) → paidFor rows id ≤ n) := by
  constructor
  · rintro ⟨final,posted,refund⟩
    have sound (rs : List (Entry K (Warranty.Restored K P I))) (initial : Nat × List (K × Nat))
        (within : ∀ id t n, losses.lookup id = some (t,n) → (initial.2.lookup id).getD 0 ≤ n)
        (run : rs.foldlM (Warranty.postRestoration seller buyer currency priceItem onset losses) initial = .ok final) :
        (∀ row ∈ rs, validRestoration seller buyer currency priceItem onset losses row) ∧
        final.1 = initial.1 + (paymentTotals rs).1 ∧
        ∀ id t n, losses.lookup id = some (t,n) → (initial.2.lookup id).getD 0 + paidFor rs id ≤ n := by
      induction rs generalizing initial with
      | nil => cases run; simpa [paymentTotals,paidFor,List.foldr] using within
      | cons row rest ih =>
        cases h : Warranty.postRestoration seller buyer currency priceItem onset losses initial row with
        | error => simp [List.foldlM,h,bind,Except.bind] at run
        | ok next =>
          obtain ⟨valid,price,damage,caps⟩ := restoration_step _ _ _ _ _ _ _ _ _ within h
          obtain ⟨tail,returned,totals⟩ := ih next caps (by simpa [List.foldlM,h,bind,Except.bind] using run)
          refine ⟨by simpa using And.intro valid tail,?_,?_⟩
          · simpa only [price,paymentTotals,List.foldr,Nat.add_assoc] using returned
          · intro id t n found
            simpa only [damage,paidFor,List.foldr,Nat.add_assoc] using totals id t n found
    obtain ⟨valid,paid,caps⟩ := sound rows (0,[]) (by simp) posted
    simp at paid caps
    exact ⟨valid,paid ▸ refund,caps⟩
  · rintro ⟨valid,refund,caps⟩
    obtain ⟨final,posted,price,_⟩ := admissible_restorations seller buyer currency priceItem onset losses rows (0,[])
      valid (by simpa using caps)
    exact ⟨final,posted,by simpa [price] using refund⟩

/-- Книга выплат принимается либо отклоняется независимо от порядка
сверенных строк, в том числе когда существует несколько причин отказа. -/
theorem restoration_order_iff [DecidableEq K] [DecidableEq P] [DecidableEq I]
    (seller buyer : P) (currency : I) (priceItem : Option I) (onset : Option Moment)
    (losses : List (K × (Moment × Nat))) (xs ys : List (Entry K (Warranty.Restored K P I)))
    (perm : IndividualThingConsistency.Reordering xs ys) (gross : Nat) :
    let accepted := fun rows => ∃ final, List.foldlM
      (Warranty.postRestoration seller buyer currency priceItem onset losses) (0,[]) rows = .ok final ∧ final.1 ≤ gross
    accepted xs ↔ accepted ys := by
  have move {a b : List (Entry K (Warranty.Restored K P I))} (order : IndividualThingConsistency.Reordering a b)
      (h : ∃ final, List.foldlM (Warranty.postRestoration seller buyer currency priceItem onset losses) (0,[]) a =
        .ok final ∧ final.1 ≤ gross) : ∃ v, List.foldlM (Warranty.postRestoration seller buyer currency priceItem onset losses) (0,[]) b = .ok v ∧ v.1 ≤ gross := by
    obtain ⟨rows,price,caps⟩ := (restorations_exact seller buyer currency priceItem onset losses a gross).mp h
    obtain ⟨final,run,cap,_,_⟩ := reordered_restorations seller buyer currency priceItem onset losses a b order gross rows price caps
    exact (show ∃ v, List.foldlM (Warranty.postRestoration seller buyer currency priceItem onset losses) (0,[]) b =
      .ok v ∧ v.1 ≤ gross from ⟨final,run,cap⟩)
  have reverse {a b : List (Entry K (Warranty.Restored K P I))} (p : IndividualThingConsistency.Reordering a b) :
      IndividualThingConsistency.Reordering b a := by
    induction p with
    | refl => exact .refl _
    | cons x _ ih => exact .cons x ih
    | swap x y rest => exact .swap y x rest
    | trans _ _ left right => exact .trans right left
  exact ⟨move perm,move (reverse perm)⟩

private def day (n : Nat) : Moment := ⟨n,0⟩

private noncomputable def automobileInputs (delivery : IndependentGuarantee.Presentation.Delivery) (accepted : Bool)
    (report : Case String → Setoff.Notice String → Basis String → Warranty.Case String String String →
      Discharge.Book String String → Except AssignedSetoff.Issue α) : Except AssignedSetoff.Issue α := do
  let sale := AssignmentSettlementExamples.automobile
  let some right := sale.rights.head? | throw AssignedSetoff.Issue.scope
  let old := sale.contract.assignor
  let buyer := sale.contract.assignee
  let debtor := right.claim.debtor
  let id := right.claim.id
  let terms := {sale.contract with description := {selection := .named id}}
  let w : Warranty.Case String String String := {
    book := {sale with contract := terms,history := {sale.history with notices := [],payments := []}}
    deal := terms.id, version := terms.version, right := id, inventoryThrough := day 25,
    acceptedObjections := if accepted then ["встречный долг"] else [] }
  let proposal : Proposal String String := {
    id := terms.id, move := ⟨id,debtor,old,buyer,⟨7,10⟩⟩, route := .agreement true true }
  let letter : Notice String String := {
    deal := terms.id, right := id, sender := old, addressedTo := debtor, namedCreditor := buyer,
    identifiesScope := true, form := .signedPaper, sent := day 8, delivery }
  let c : Case String := {
    contract := right.contract, dueDay := 20, chain := {base := {
      claim := ⟨id,debtor,old,.money right.claim.item,right.claim.quantity,true,.ordinary⟩,
      opening := right.arose, completeThrough := day 25, proposal, scope := {principal := .whole},
      notices := [letter] }} }
  let advance : Security.Installments String String := ⟨"возврат",old,debtor,3,4000,[⟨9,4000⟩],by decide,[]⟩
  let schedule := Delay.Schedule.ofInstallments "аванс" "срок" advance 10 (day 25)
  let other : Discharge.Book String String := {duties := [⟨{schedule},true⟩]}
  let n : Setoff.Notice String := {
    id := "зачёт", declarant := debtor, recipient := buyer, delivery := .received 22,
    active := Setoff.Claim.ofInstallments "аванс" right.claim.item advance, passive := c.price }
  let basis : Basis String := ⟨"встречный долг",n.active.target,day 3,true⟩
  report c n basis w other

private noncomputable def automobileCase (receipt : Nat) (accepted : Bool)
    (report : Case String → Setoff.Notice String → Basis String → Warranty.Case String String String →
      Setoff.Result String → α) :=
  automobileInputs (.received (day receipt)) accepted fun c n basis w other => do
    let some result ← assess c other basis n | throw .scope
    return report c n basis w result.ledger

private noncomputable def automobileReview (receipt : Nat) (caused accepted : Bool) (known : Moment) :=
  automobileCase receipt accepted fun c n basis w ledger =>
    let (amount,_,review) := reviewPosting c n basis w caused (day 23) (day 22) known ledger
    (amount,review.map (fun (v : Warranty.Review String) => (v.breaches.map Prod.fst,v.excluded)))

private def why := Warranty.Reason.objection "встречный долг"

example : automobileReview 8 true false (day 25) = .ok (0,.ok ([],[])) ∧
    automobileReview 10 true false (day 25) = .ok (4000,.ok ([why],[])) ∧
    automobileReview 10 true true (day 25) = .ok (4000,.ok ([],[why])) ∧
    automobileReview 10 false false (day 25) = .ok (4000,.ok ([],[])) ∧
    automobileReview 10 true false (day 22) = .ok (4000,.ok ([],[])) := by
  exact ⟨rfl,rfl,rfl,rfl,rfl⟩


private noncomputable def automobileBalance (assessment : Option Warranty.Refund) (pricePaid lossPaid : Nat)
    (c : Case String) (n : Setoff.Notice String) (basis : Basis String) (w : Warranty.Case String String String)
    (ledger : Setoff.Result String) :=
    let seller := w.book.contract.assignor
    let buyer := w.book.contract.assignee
    let restored := fun (id : String) (head : Warranty.Head String) (units : Nat) => Entry.mk w.right id (day 24)
      (Warranty.Restored.mk head seller buyer "RUB" units none)
    let remedies : Warranty.Remedies String String String := {
      deal := w.deal, version := w.version, right := w.right, buyer, seller, currency := "RUB",
      completeThrough := day 25,
      assessment := assessment.map (fun a => ⟨why,day 22,day 23,a⟩),
      losses := [⟨w.right,"расход",day 22,⟨why,"RUB",day 23,700,100,200⟩⟩],
      restored := [restored "возврат" .price pricePaid,restored "платёж" (.damage "расход") lossPaid] }
    let (amount,recovery) := recoveryPosting c n basis w remedies true (day 23) (day 24) (day 25) ledger
    (amount,recovery.map (fun (v : Warranty.Recovery String) => (v.returnDue,v.lossDue)))

private noncomputable def automobileRecovery (receipt : Nat) (accepted : Bool)
    (assessment : Option Warranty.Refund) (pricePaid lossPaid : Nat) :=
  automobileCase receipt accepted (automobileBalance assessment pricePaid lossPaid)

private noncomputable def disputedRecovery (pricePaid lossPaid : Nat) :=
  automobileInputs .unproved false fun c n basis w other => do
    let some cut := n.delivered | throw .scope
    let (some grant,duty) ← (c.snapshot cut).mapError AssignedSetoff.Issue.transfer | throw .scope
    let state ← (c.chain.atTime cut).mapError AssignedSetoff.Issue.transfer
    let counter ← (other.findDuty n.active.target).mapError AssignedSetoff.Issue.history
    let asked ← (counter.range n.active.extent).mapError AssignedSetoff.Issue.history
    let book := {other with duties := duty :: other.duties}
    let unchanged ← (Setoff.evaluate book [] cut).mapError AssignedSetoff.Issue.history
    let docs ← (Defences.originalNoticeWindows c.chain cut {}).mapError AssignedSetoff.Issue.notice
    let outcomes := NoticeBoundarySearch.postings book state.account.holder unchanged asked grant.part
      .sarbash2016 n counter basis.arisen cut docs.1 docs.2 [] []
    return outcomes.map (fun entry => entry.map (automobileBalance (some (.proportional 4 10)) pricePaid lossPaid c n basis w))

example : disputedRecovery 0 0 = .ok [.ok (4000,.ok (2800,400)),.ok (0,.ok (0,0))] ∧
    disputedRecovery 800 100 = .ok [.ok (4000,.ok (2000,300)),.ok (0,.error .settlement)] ∧
    disputedRecovery 0 100 = .ok [.ok (4000,.ok (2800,300)),.ok (0,.error .settlement)] ∧
    disputedRecovery 2801 0 = .ok [.ok (4000,.error .settlement),.ok (0,.error .settlement)] := by
  exact ⟨rfl,rfl,rfl,rfl⟩

/-- Цена единственного права — 7000. Пропорция 4/10 задаётся отдельной
оценкой; в дополнительный убыток не включаются 200, покрытые возвратом. -/
example : automobileRecovery 10 false (some (.proportional 4 10)) 800 100 = .ok (4000,.ok (2000,300)) ∧
    automobileRecovery 10 false none 0 0 = .ok (4000,.error .allocation) ∧
    automobileRecovery 10 false (some (.proportional 4 10)) 2801 100 = .ok (4000,.error .settlement) ∧
    automobileRecovery 10 true none 0 0 = .ok (4000,.ok (0,0)) ∧
    automobileRecovery 8 false none 0 0 = .ok (0,.ok (0,0)) := by
  exact ⟨rfl,rfl,rfl,rfl,rfl⟩

end Obligations.Audit.AssignedSetoffWarranty
