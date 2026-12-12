import Audit.PaymentDirectionConsistency
import Obligations.SuretyExtinction

namespace Obligations.Audit.PaymentSuretyConsistency
open PaymentAllocation Consistency PaymentDischargeConsistency Surety Security

private def orderFor : Direction Side → Order
  | .atPayment side | .promptlyAfter side => .only side
  | .late | .absent => .firstThen .second

private def named (first second : K) : Direction Side → Direction K
  | .atPayment side => .atPayment (match side with | .first => first | .second => second)
  | .promptlyAfter side => .promptlyAfter (match side with | .first => first | .second => second)
  | .late => .late
  | .absent => .absent

private def rows (f : RecoveryFile K P) (other : Installments K P) (day : Nat) (s : Amounts) :
    List (Receipt K) :=
  [⟨f.loan.id,day,.principal,s.first,none⟩,⟨other.id,day,.principal,s.second,none⟩]

/-- Для двух полностью подлежащих исполнению займов, из которых только
первый обеспечен, журнал поручительства получает обе доли того же платежа. -/
theorem postAcrossLoans_of_allocation [DecidableEq K] [DecidableEq P]
    (f : RecoveryFile K P) (other : Installments K P) (day cash : Nat) (dir : Direction Side)
    (parts : PrincipalParts) (policy : Imputation)
    (identified : other.id ≠ f.loan.id) (debtor : other.debtor = f.loan.debtor)
    (creditor : other.creditor = f.loan.creditor)
    (checked : f.principalParts day policy = .ok parts) (covered : parts.secured ≠ 0)
    (s : Amounts) :
    let first := loanPosition (postedInstallments f.loan f.journal) f.status f.calendar day
    let second := (postedInstallments other f.journal).position day
    first.balance = first.due → second.balance = second.due →
    (orderFor dir).Allows ⟨first.due,second.due⟩ cash s →
    postAcrossLoans f other day cash (named f.loan.id other.id dir) policy =
      .ok (f.journal ++ rows f other day s) := by
  intro first second full₁ full₂ allowed
  have allocated := (orderFor dir).allocate_complete _ _ _ allowed
  have eq₁ : (loanPosition (postedInstallments f.loan f.journal) f.status f.calendar day).balance = first.due := full₁
  have eq₂ : ((postedInstallments other f.journal).position day).balance = second.due := full₂
  cases dir with
  | absent | late =>
    simp [orderFor] at allocated
    simp [postAcrossLoans,named,identified,debtor,creditor,checked,covered,eq₁,eq₂,first,second,
      pure,Except.pure,bind,Except.bind,Except.mapError,rows] at allocated ⊢
    rw [allocated]
  | atPayment side | promptlyAfter side =>
    cases side <;> simp [orderFor] at allocated <;>
      simp [postAcrossLoans,named,identified,debtor,creditor,checked,covered,eq₁,eq₂,first,second,
        pure,Except.pure,bind,Except.bind,Except.mapError,rows] at allocated ⊢ <;>
      rw [allocated] <;> rfl

/-- В журнал исполнения займов поступает только зачтённая часть платежа.
Незачисленные средства остаются отдельной величиной ведомости. -/
theorem report_to_surety_journal [DecidableEq K] [DecidableEq P]
    (a : Assessment PaymentConsistency.History Unit) (facts : PaymentDirectionConsistency.Facts)
    (f : RecoveryFile K P) (other : Installments K P) (dir : Direction Side)
    (parts : PrincipalParts) (policy : Imputation)
    (identified : other.id ≠ f.loan.id) (debtor : other.debtor = f.loan.debtor)
    (creditor : other.creditor = f.loan.creditor)
    (checked : f.principalParts a.cut.day policy = .ok parts) (covered : parts.secured ≠ 0)
    (clock : a.knownThrough.before a.cut = false)
    (chosen : facts.order a.cut.day = .ok (orderFor dir)) (s : Amounts) (out : Account → Nat)
    (report : PaymentDirectionConsistency.report a facts = .ok (s,out)) :
    let first := loanPosition (postedInstallments f.loan f.journal) f.status f.calendar a.cut.day
    let second := (postedInstallments other f.journal).position a.cut.day
    first.balance = first.due → second.balance = second.due →
    a.history.balances = ⟨first.due,second.due⟩ →
    let used := min a.history.paid (room (orderFor dir) a.history.balances)
    postAcrossLoans f other a.cut.day used (named f.loan.id other.id dir) policy =
      .ok (f.journal ++ rows f other a.cut.day s) ∧
      used + out .unapplied = a.history.paid ∧
      out (.debt .first) + s.first = first.due ∧ out (.debt .second) + s.second = second.due := by
  intro first second full₁ full₂ balances used
  obtain ⟨k,sel,w⟩ := (PaymentDirectionConsistency.report_iff_witness a facts clock s out).mp report
  cases Except.ok.inj (sel.symm.trans chosen)
  have allowed := w.1.1
  change (orderFor dir).Allows a.history.balances used s at allowed
  obtain ⟨sides,unused⟩ := w.1.2.2
  have one := sides .first
  have two := sides .second
  change out (.debt .first) + s.first = a.history.balances.first at one
  change out (.debt .second) + s.second = a.history.balances.second at two
  have sum := allowed.2.2.1
  refine ⟨postAcrossLoans_of_allocation f other _ used dir parts policy identified debtor creditor
    checked covered s full₁ full₂ (balances ▸ allowed),?_,?_,?_⟩
  · change out .unapplied + s.total = a.history.paid at unused
    omega
  · simpa [balances] using one
  · simpa [balances] using two

private theorem splitReceipts (g : Receipt K → Option RecipientPayment.AmountOnDay)
    (xs ys : List (Receipt K)) : (xs ++ ys).filterMap g = xs.filterMap g ++ ys.filterMap g := by
  induction xs with
  | nil => rfl
  | cons x xs ih => cases h : g x <;> simp [List.filterMap,h,ih]

private theorem payments_after_rows [DecidableEq K] (a : Installments K P)
    (journal : List (Receipt K)) (more : List (Receipt K)) (posted : RecipientPayment.AmountOnDay)
    (matched : (more.filterMap (fun r => if r.debt = a.id && r.part = .principal then
      some (⟨r.day,r.amount⟩ : RecipientPayment.AmountOnDay) else none)) = [posted]) (cut : Nat) :
    totalBy (postedInstallments a (journal ++ more)).payments cut =
      totalBy (postedInstallments a journal).payments cut + (if posted.day ≤ cut then posted.amount else 0) := by
  simp [postedInstallments,splitReceipts,matched,totalBy,List.foldl_append,List.foldl]
  split <;> simp_all <;> omega

private theorem position_after_credit (a b : Installments K P) (status : LoanStatus)
    (cal : PerformanceTerm.Calendar) (cut credit : Nat)
    (opened : b.openedOn = a.openedOn) (principal : b.principal = a.principal)
    (dues : b.schedule = a.schedule)
    (paid : totalBy b.payments cut = totalBy a.payments cut + credit) :
    let old := loanPosition a status cal cut
    let current := loanPosition b status cal cut
    current.balance = old.balance - credit ∧ current.due = old.due - credit := by
  cases status with
  | binding =>
    simp [loanPosition,Installments.position,Installments.positionAfterReturns,opened,principal,dues,paid]
    split <;> omega
  | invalid term =>
    simp [loanPosition,Installments.position,Installments.positionAfterReturns,opened,principal,paid]
    split <;> split <;> simp_all <;> omega

/-- Фактически зачисленная выплата поручителя в счёт капитала. -/
def creditSuretyPrincipal (f : RecoveryFile K P) (day amount : Nat) : RecoveryFile K P :=
  {f with journal := f.journal ++ [⟨f.loan.id,day,.principal,amount,some f.terms.id⟩]}

/-- На каждом срезе одна проводка уменьшает капитал у кредитора и
увеличивает сумму выплат поручителя. Если прежние возмещения покрыты
прежними выплатами, на ту же величину возрастает невозмещённая сумма. -/
theorem surety_principal_transfer [DecidableEq K] (f : RecoveryFile K P) (day cut amount : Nat) :
    let g := creditSuretyPrincipal f day amount
    let credit := if day ≤ cut then amount else 0
    let position := fun (x : RecoveryFile K P) =>
      loanPosition (postedInstallments x.loan x.journal) x.status x.calendar cut
    (position g).balance = (position f).balance - credit ∧
      (position g).due = (position f).due - credit ∧
      g.paid cut = f.paid cut + credit ∧
      (totalBy f.returnedToSurety cut ≤ f.paid cut →
        g.unreimbursed cut = f.unreimbursed cut + credit) := by
  intro g credit position
  let row : Receipt K := ⟨f.loan.id,day,.principal,amount,some f.terms.id⟩
  have posted := payments_after_rows f.loan f.journal [row] ⟨day,amount⟩
    (by simp [row,List.filterMap]) cut
  have pos := position_after_credit (postedInstallments f.loan f.journal)
    (postedInstallments f.loan (f.journal ++ [row])) f.status f.calendar cut credit rfl rfl rfl posted
  have paid : g.paid cut = f.paid cut + credit := by
    by_cases h : day ≤ cut <;>
      simp [g,credit,creditSuretyPrincipal,RecoveryFile.paid,received,List.foldl_append,List.foldl,h]
  refine ⟨pos.1,pos.2,paid,?_⟩
  intro bounded
  change g.paid cut - totalBy f.returnedToSurety cut = (f.paid cut - totalBy f.returnedToSurety cut) + credit
  rw [paid]
  omega

/-- Общая сумма остатка капитала у кредитора и невозмещённой выплаты у
поручителя сохраняется. Требование к должнику учитывает срок возмещения. -/
theorem principal_claims_after_transfer [DecidableEq K] [DecidableEq P]
    (f : RecoveryFile K P) (day cut amount payableFrom : Nat)
    (valid : f.terms.check = .ok ())
    (selected : f.terms.selects f.loan.id f.loan.debtor f.loan.creditor = true) :
    let balance := fun (x : RecoveryFile K P) =>
      (loanPosition (postedInstallments x.loan x.journal) x.status x.calendar cut).balance
    let g := creditSuretyPrincipal f day amount
    let credit := if day ≤ cut then amount else 0
    credit ≤ balance f → totalBy f.returnedToSurety cut ≤ f.paid cut →
      balance g + g.unreimbursed cut = balance f + f.unreimbursed cut ∧
      g.againstDebtor cut payableFrom (.originalTerms 0) =
        .ok (Money.paymentDuty f.loan.debtor f.terms.surety id
          (if payableFrom ≤ cut then f.unreimbursed cut + credit else 0)) := by
  intro balance g credit within reimbursed
  obtain ⟨decreased,_,_,increased⟩ := surety_principal_transfer f day cut amount
  change balance g = balance f - credit at decreased
  have moved : g.unreimbursed cut = f.unreimbursed cut + credit := increased reimbursed
  constructor
  · rw [decreased,moved]
    omega
  · rw [g.principalAgainstDebtor cut payableFrom valid selected,moved]
    rfl

/-- На каждом дневном срезе журнал уменьшает капитал и подлежащую
исполнению часть каждого займа на его долю, начиная с дня проводки. -/
theorem positions_after_rows [DecidableEq K] (f : RecoveryFile K P) (other : Installments K P)
    (identified : other.id ≠ f.loan.id) (day cut : Nat) (s : Amounts) :
    let journal := f.journal ++ rows f other day s
    let before₁ := loanPosition (postedInstallments f.loan f.journal) f.status f.calendar cut
    let after₁ := loanPosition (postedInstallments f.loan journal) f.status f.calendar cut
    let before₂ := (postedInstallments other f.journal).position cut
    let after₂ := (postedInstallments other journal).position cut
    let x := if day ≤ cut then s.first else 0
    let y := if day ≤ cut then s.second else 0
    after₁.balance = before₁.balance - x ∧ after₁.due = before₁.due - x ∧
      after₂.balance = before₂.balance - y ∧ after₂.due = before₂.due - y := by
  have one := payments_after_rows f.loan f.journal (rows f other day s) ⟨day,s.first⟩
    (by simp [rows,List.filterMap,identified]) cut
  have two := payments_after_rows other f.journal (rows f other day s) ⟨day,s.second⟩
    (by simp [rows,List.filterMap,Ne.symm identified]) cut
  have first := position_after_credit (postedInstallments f.loan f.journal) (postedInstallments f.loan (f.journal ++ rows f other day s)) f.status f.calendar cut _ rfl rfl rfl one
  have second := position_after_credit (postedInstallments other f.journal) (postedInstallments other (f.journal ++ rows f other day s)) .binding f.calendar cut _ rfl rfl rfl two
  exact ⟨first.1,first.2,second⟩

/-- При погашении сначала необеспеченной части платёж должника сохраняет
лимит выплат по поручительству. Обеспеченная часть ограничена новым
остатком капитала и ранее обеспеченной суммой. -/
theorem secured_after_rows [DecidableEq K] [DecidableEq P]
    (f : RecoveryFile K P) (other : Installments K P) (identified : other.id ≠ f.loan.id)
    (day : Nat) (s : Amounts) (p : PrincipalParts) (read : f.principalParts day = .ok p) :
    let journal := f.journal ++ rows f other day s
    let balance := (loanPosition (postedInstallments f.loan f.journal) f.status f.calendar day).balance - s.first
    let secured := min p.secured balance
    ({f with journal := journal}).principalParts day = .ok ⟨secured,balance-secured⟩ := by
  dsimp only
  have bal := (positions_after_rows f other identified day day s).1
  simp only [Nat.le_refl,if_true] at bal
  have unchanged : received (f.journal ++ rows f other day s) day (fun r => r.under = some f.terms.id) =
      received f.journal day (fun r => r.under = some f.terms.id) := by
    simp [received,rows,List.foldl_append,List.foldl]
  unfold RecoveryFile.principalParts at read ⊢
  cases valid : f.terms.check with
  | error err => simp [valid,Except.mapError,bind,Except.bind] at read
  | ok u =>
    cases u
    cases selected : f.terms.selects f.loan.id f.loan.debtor f.loan.creditor <;>
      cases scope : f.terms.scope <;>
      simp [valid,selected,scope,Except.mapError,bind,Except.bind,pure,Except.pure,
        throw,MonadExceptOf.throw,bal,unchanged] at read ⊢
    cases read
    split <;> simp_all
    cases f.terms.totalPaymentLimit <;> simp [Option.elim] <;> omega

/-- При договорном приоритете обеспеченной части дата зачисления определяет,
расходует ли платёж свободный предел поручительства на рассматриваемом срезе. -/
theorem agreed_parts_after_rows [DecidableEq K] [DecidableEq P]
    (f : RecoveryFile K P) (other : Installments K P) (identified : other.id ≠ f.loan.id)
    (day cut : Nat) (s : Amounts) (p : PrincipalParts)
    (read : f.principalParts cut .securedFirstByAgreement = .ok p) :
    let journal := f.journal ++ rows f other day s
    let x := if day ≤ cut then s.first else 0
    let balance := (loanPosition (postedInstallments f.loan f.journal) f.status f.calendar cut).balance - x
    let secured := if f.terms.effectiveFrom ≤ day then p.secured - x else min p.secured balance
    ({f with journal := journal}).principalParts cut .securedFirstByAgreement =
      .ok ⟨secured,balance-secured⟩ := by
  dsimp only
  have bal := (positions_after_rows f other identified day cut s).1
  have unchanged : received (f.journal ++ rows f other day s) cut (fun r => r.under = some f.terms.id) =
      received f.journal cut (fun r => r.under = some f.terms.id) := by
    simp [received,rows,List.foldl_append,List.foldl]
  let applies := fun r : Receipt K => decide (r.debt = f.loan.id) && decide (r.part = .principal) &&
    r.under.isNone && decide (f.terms.effectiveFrom ≤ r.day)
  have update : received (f.journal ++ rows f other day s) cut applies =
      received f.journal cut applies + (if f.terms.effectiveFrom ≤ day ∧ day ≤ cut then s.first else 0) := by
    by_cases active : f.terms.effectiveFrom ≤ day <;> by_cases visible : day ≤ cut <;>
      simp [received,rows,List.foldl_append,List.foldl,applies,active,visible,identified]
  unfold RecoveryFile.principalParts at read ⊢
  cases valid : f.terms.check with
  | error err => simp [valid,Except.mapError,bind,Except.bind] at read
  | ok u =>
    cases u
    cases selected : f.terms.selects f.loan.id f.loan.debtor f.loan.creditor <;>
      cases scope : f.terms.scope <;>
      simp [valid,selected,scope,Except.mapError,bind,Except.bind,pure,Except.pure,
        throw,MonadExceptOf.throw,bal,unchanged] at read ⊢
    cases read
    dsimp only [applies] at update
    rw [update]
    split <;> cases f.terms.totalPaymentLimit <;>
      by_cases active : f.terms.effectiveFrom ≤ day <;> by_cases visible : day ≤ cut <;>
      simp [Option.elim,active,visible] <;> omega

/-- Результат публичной проводки одновременно даёт остатки обоих займов
из их графиков и обеспеченную часть первого долга на дату платежа. -/
theorem report_to_secured_balance [DecidableEq K] [DecidableEq P]
    (a : Assessment PaymentConsistency.History Unit) (facts : PaymentDirectionConsistency.Facts)
    (f : RecoveryFile K P) (other : Installments K P) (dir : Direction Side)
    (p : PrincipalParts) (identified : other.id ≠ f.loan.id)
    (debtor : other.debtor = f.loan.debtor) (creditor : other.creditor = f.loan.creditor)
    (read : f.principalParts a.cut.day = .ok p) (covered : p.secured ≠ 0)
    (clock : a.knownThrough.before a.cut = false) (chosen : facts.order a.cut.day = .ok (orderFor dir))
    (s : Amounts) (out : Account → Nat) (report : PaymentDirectionConsistency.report a facts = .ok (s,out)) :
    let day := a.cut.day
    let first := loanPosition (postedInstallments f.loan f.journal) f.status f.calendar day
    let second := (postedInstallments other f.journal).position day
    first.balance = first.due → second.balance = second.due →
    a.history.balances = ⟨first.due,second.due⟩ →
    let used := min a.history.paid (room (orderFor dir) a.history.balances)
    ∃ journal, postAcrossLoans f other day used (named f.loan.id other.id dir) = .ok journal ∧
      (loanPosition (postedInstallments f.loan journal) f.status f.calendar day).due = out (.debt .first) ∧
      ((postedInstallments other journal).position day).due = out (.debt .second) ∧
      ({f with journal := journal}).principalParts day =
        .ok ⟨min p.secured (out (.debt .first)),out (.debt .first) - min p.secured (out (.debt .first))⟩ := by
  intro day first second full₁ full₂ balances used
  obtain ⟨written,_,left,right⟩ := report_to_surety_journal a facts f other dir p .unsecuredFirst
    identified debtor creditor read covered clock chosen s out report full₁ full₂ balances
  change out (.debt .first) + s.first = first.due at left
  change out (.debt .second) + s.second = second.due at right
  have one : first.due - s.first = out (.debt .first) := by omega
  have two : second.due - s.second = out (.debt .second) := by omega
  obtain ⟨_,d₁,_,d₂⟩ := positions_after_rows f other identified day day s
  simp only [Nat.le_refl,if_true] at d₁ d₂
  refine ⟨_,written,d₁.trans one,d₂.trans two,?_⟩
  have cap := secured_after_rows f other identified day s p read
  change first.balance = first.due at full₁
  have remaining : first.balance - s.first = out (.debt .first) := full₁ ▸ one
  simpa only [← remaining] using cap

/-- При договорном порядке размер взыскания после проводки ограничен
обеспеченным остатком. Оценка возражений, требования и просрочки производится
на том же обновлённом деле. -/
theorem agreed_collection_after_rows [DecidableEq K] [DecidableEq P]
    (f : RecoveryFile K P) (other : Installments K P) (identified : other.id ≠ f.loan.id)
    (day cut : Nat) (s : Amounts) (p : PrincipalParts)
    (read : f.principalParts cut .securedFirstByAgreement = .ok p)
    (demand : DemandFacts) (hearing : Option (Hearing K P)) :
    let updated := {f with journal := f.journal ++ rows f other day s}
    let x := if day ≤ cut then s.first else 0
    let balance := (loanPosition (postedInstallments f.loan f.journal) f.status f.calendar cut).balance - x
    let secured := if f.terms.effectiveFrom ≤ day then p.secured - x else min p.secured balance
    updated.collectiblePrincipal cut demand hearing .securedFirstByAgreement =
      (updated.collectiblePrincipal cut demand hearing).map (fun n => min n secured) := by
  intro updated x balance secured
  have cap : updated.principalParts cut .securedFirstByAgreement = .ok ⟨secured,balance-secured⟩ :=
    agreed_parts_after_rows f other identified day cut s p read
  let debt := loanDebt updated.loan updated.status updated.calendar cut updated.journal {} demand
  let assessment := (updated.terms.amount cut [debt] updated.journal none hearing).mapError EndIssue.terms
  change (assessment.bind (fun n => (updated.principalParts cut .securedFirstByAgreement).bind
    (fun parts => .ok (min n parts.secured)))) = (assessment.bind Except.ok).map (fun n => min n secured)
  rw [cap]
  cases assessment <;> rfl

private def loan (key amount : Nat) : Installments Nat String :=
  ⟨key,"компания","банк",1,amount,[⟨5,amount⟩],by simp,[]⟩

private def securedFile : RecoveryFile Nat String where
  loan := loan 1 100
  terms := {
    id := 7,debtor := "компания",creditor := "банк",surety := "поручитель",
    formation := .writtenAgreement,scope := .specified 1,effectiveFrom := 0,totalPaymentLimit := some 50}

private def compareBooks (paid : Nat) (dir : Direction Side) : Except EndIssue (Nat × Nat × Nat × Nat) := do
  let facts : PaymentDirectionConsistency.Facts :=
    ⟨.dated 5 5,.securedOtherwise,.unsecured,fun _ => false,dir⟩
  let a : Assessment PaymentConsistency.History Unit := ⟨⟨⟨100,60⟩,paid,orderFor dir⟩,⟨7,0⟩,⟨7,0⟩,()⟩
  let (s,out) ← (PaymentDirectionConsistency.report a facts).mapError .allocation
  let journal ← postAcrossLoans securedFile (loan 2 60) 7 s.total (named 1 2 dir)
  let collectible ← ({securedFile with journal := journal}).collectiblePrincipal 7
  return (out (.debt .first),out (.debt .second),out .unapplied,collectible)

/-- При сумме 70 общий остаток 90 одинаков для двух версий, но размер
требования к поручителю различается. При превышении остатка назначенного
долга излишек исключён из журнала. -/
theorem surety_direction_examples :
    compareBooks 70 .absent = .ok (90,0,0,50) ∧
    compareBooks 70 (.atPayment .first) = .ok (30,60,0,30) ∧
    compareBooks 70 (.atPayment .second) = .ok (100,0,10,50) ∧
    compareBooks 150 (.atPayment .first) = .ok (0,60,50,0) := by
  exact ⟨rfl,rfl,rfl,rfl⟩

/-- Один и тот же платёж в день 7, срез в день 9. Выдача поручительства
до, в день или после платежа меняет расходование его предела. -/
theorem agreed_effective_date_examples :
    let afterPayment := fun start =>
      let f := {securedFile with terms := {securedFile.terms with effectiveFrom := start}}
      let updated := {f with journal := rows f (loan 2 60) 7 ⟨40,0⟩}
      (updated.collectiblePrincipal 9,updated.collectiblePrincipal 9 {} none .securedFirstByAgreement)
    afterPayment 6 = (.ok 50,.ok 10) ∧ afterPayment 7 = (.ok 50,.ok 10) ∧
      afterPayment 8 = (.ok 50,.ok 50) := by
  exact ⟨rfl,rfl,rfl⟩

end Obligations.Audit.PaymentSuretyConsistency
