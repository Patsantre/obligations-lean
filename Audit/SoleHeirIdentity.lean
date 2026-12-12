import Obligations.Death
import Audit.OpenPartsConsistency

namespace Obligations.Audit.SoleHeirIdentity
open Death ClaimTransfer
open Surety (Moment)
open ClaimTransfer.Statutory (Evidence)

/-- Расход наследственного предела по другим долгам этого наследодателя.
Используется порядок отбора и сверки выписок из расчёта наследственного пассива. -/
def estateRows [DecidableEq P] (e : Death.Event P) (who : P) (estate : Estate P Item)
    (cut : Moment) : Except Death.Issue (List (Entry String (P × Nat))) := do
  let rows ← (rowsThrough e.id e.when cut estate.otherEstatePayments true).mapError
    (fun err => Death.Issue.debt (.ledger err))
  if rows.any (fun row => row.event.1 != who) then throw .scope
  return rows

def otherUsed [DecidableEq P] (e : Death.Event P) (who : P) (estate : Estate P Item)
    (cut : Moment) : Except Death.Issue Nat :=
  (estateRows e who estate cut).map (fun rows => rows.foldl (fun n row => n + row.event.2) 0)

private def coveredAmount (who : P) (cap used amount : Nat) : Except Death.Issue Nat := do
  let holder : StatutoryDebt.Holder P := ⟨who,.estate (some cap)⟩
  let available ← (holder.amount amount used).mapError Death.Issue.debt
  if available < amount then throw .scope
  return amount

theorem covered_iff (who : P) (cap used amount out : Nat) :
    coveredAmount who cap used amount = .ok out ↔ amount = out ∧ used + amount ≤ cap := by
  unfold coveredAmount StatutoryDebt.Holder.amount
  by_cases over : used > cap
  · simp [over,Except.mapError,bind,Except.bind]
    omega
  · simp [over,Except.mapError,bind,Except.bind,Surety.Heir.available,pure,Except.pure,throw,MonadExceptOf.throw]
    split <;> simp_all <;> omega

structure EstateBudget where
  outstanding : Nat
  value : Nat
  alreadyUsed : Nat
  deriving DecidableEq

/-- Общие исходные данные для проверки полного покрытия и для расчёта
при конкуренции. В журнале чужих долгов учтены только зачтённые платежи. -/
def estateBudget [DecidableEq P] (e : Death.Event P) (bond : Death.Bond P)
    (book : Discharge.Book String P) (estate : Estate P Item) (cut known : Moment) :
    Except Death.Issue EstateBudget := do
  let amount ← e.opening bond .debtor book cut known
  if bond.key.creditor = bond.key.debtor then throw .scope
  let [heir] := estate.heirs | throw .scope
  if heir.person ≠ bond.key.creditor then throw .scope
  if estate.identified.atTime known != some true then throw .evidence
  let .decided true accepted := heir.accepted | throw .evidence
  if accepted.before e.when then throw .date
  if known.before accepted then throw .evidence
  if estate.journal.any (fun row => row.right == bond.key.duty && !cut.before row.time) then throw .scope
  let some cap := heir.value | throw (.debt .valuation)
  let used ← otherUsed e bond.key.creditor estate cut
  return ⟨amount,cap,used⟩

def openingAmount [DecidableEq P] (e : Death.Event P) (bond : Death.Bond P)
    (book : Discharge.Book String P) (estate : Estate P Item) (cut known : Moment) :
    Except Death.Issue Nat := do
  let b ← estateBudget e bond book estate cut known
  coveredAmount bond.key.creditor b.value b.alreadyUsed b.outstanding

theorem budget_facts [DecidableEq P] (e : Death.Event P) (bond : Death.Bond P)
    (book : Discharge.Book String P) (estate : Estate P Item) (cut known : Moment) (b : EstateBudget)
    (budget : estateBudget e bond book estate cut known = .ok b) :
    e.opening bond .debtor book cut known = .ok b.outstanding ∧
    otherUsed e bond.key.creditor estate cut = .ok b.alreadyUsed ∧
    estate.identified.atTime known = some true ∧
    ∃ stamp, estate.heirs = [⟨bond.key.creditor,.decided true stamp,some b.value⟩] ∧
      stamp.before e.when = false ∧ known.before stamp = false := by
  unfold estateBudget at budget
  cases opened : e.opening bond .debtor book cut known with
  | error err => simp [opened,bind,Except.bind] at budget
  | ok n =>
    simp only [opened,bind,Except.bind,pure,Except.pure,throw,MonadExceptOf.throw] at budget
    split at budget <;> try contradiction
    cases heirs : estate.heirs with
    | nil => simp [heirs,pure,Except.pure,throw,MonadExceptOf.throw] at budget
    | cons h tail =>
      cases tail with
      | cons _ _ => simp [heirs,pure,Except.pure,throw,MonadExceptOf.throw] at budget
      | nil =>
        rw [heirs] at budget
        cases h with
        | mk who acceptance value =>
          by_cases person : who = bond.key.creditor
          · subst who
            cases fact : estate.identified.atTime known with
            | none => simp [fact,pure,Except.pure,throw,MonadExceptOf.throw] at budget
            | some established =>
              cases established <;> simp [fact,pure,Except.pure,throw,MonadExceptOf.throw] at budget
              cases acceptance with
              | pending => contradiction
              | decided accepted stamp =>
                cases accepted <;> simp [pure,Except.pure,throw,MonadExceptOf.throw] at budget
                cases late : stamp.before e.when <;> cases unseen : known.before stamp <;>
                  simp [late,unseen,pure,Except.pure,throw,MonadExceptOf.throw] at budget
                split at budget <;> try contradiction
                cases value with
                | none => contradiction
                | some cap =>
                  cases spent : otherUsed e bond.key.creditor estate cut with
                  | error err => simp [spent] at budget
                  | ok used =>
                    have eq : (⟨n,cap,used⟩ : EstateBudget) = b := by simpa [spent] using budget
                    subst b
                    exact ⟨rfl,rfl,rfl,stamp,rfl,late,unseen⟩
          · simp [person,pure,Except.pure,throw,MonadExceptOf.throw] at budget

/-- Любой успешный расчёт раскрывает основание перехода, его временные
границы и достаточный предел ответственности именно этого наследника. -/
theorem opening_with_capacity [DecidableEq P] (e : Death.Event P) (bond : Death.Bond P)
    (book : Discharge.Book String P) (estate : Estate P Item) (cut known : Moment) (amount : Nat)
    (read : openingAmount e bond book estate cut known = .ok amount) :
    e.opening bond .debtor book cut known = .ok amount ∧
    estate.identified.atTime known = some true ∧
    ∃ stamp cap, estate.heirs = [⟨bond.key.creditor,.decided true stamp,some cap⟩] ∧
      stamp.before e.when = false ∧ known.before stamp = false ∧
      ∃ used, otherUsed e bond.key.creditor estate cut = .ok used ∧ used + amount ≤ cap := by
  unfold openingAmount at read
  cases budget : estateBudget e bond book estate cut known with
  | error err => simp [budget,bind,Except.bind] at read
  | ok b =>
    have h : coveredAmount bond.key.creditor b.value b.alreadyUsed b.outstanding = .ok amount := by
      simpa [budget,bind,Except.bind] using read
    obtain ⟨balance,bound⟩ := (covered_iff ..).mp h
    clear h read
    obtain ⟨op,used,id,stamp,heirs,l,s⟩ := budget_facts e bond book estate cut known b budget
    subst amount
    exact ⟨op,id,stamp,b.value,heirs,l,s,b.alreadyUsed,used,bound⟩

theorem opening_facts [DecidableEq P] (e : Death.Event P) (bond : Death.Bond P)
    (book : Discharge.Book String P) (estate : Estate P Item) (cut known : Moment) (amount : Nat)
    (read : openingAmount e bond book estate cut known = .ok amount) :
    e.opening bond .debtor book cut known = .ok amount ∧
    estate.identified.atTime known = some true ∧
    ∃ stamp cap, estate.heirs = [⟨bond.key.creditor,.decided true stamp,some cap⟩] ∧
      stamp.before e.when = false ∧ known.before stamp = false ∧ amount ≤ cap := by
  obtain ⟨op,id,stamp,cap,heirs,l,s,_,_,bound⟩ := opening_with_capacity e bond book estate cut known amount read
  exact ⟨op,id,stamp,cap,heirs,l,s,by omega⟩

structure Result where
  remaining : Nat
  byIdentity : Nat
  byPerformanceAfterOpening : Nat
  deriving DecidableEq

/-- На открытии наследства берётся непогашенный остаток. К нему применяется
тот же расчёт совпадения лиц, что и при приобретении требования должником. -/
def onIdentity [DecidableEq P] (key : Death.Key P) (amount : Nat) (rule : IdentityRule) :
    Except ClaimTransfer.Issue Result := do
  let claim : Claim String P Unit := ⟨key.duty,key.creditor,key.creditor,(),amount,true,.ordinary⟩
  let s ← (Account.opening claim).afterAcquisition key.creditor rule
  return ⟨s.remaining,s.byIdentity,s.byPerformance⟩

inductive AssessmentIssue where
  | opening (why : Death.Issue) | identity (why : ClaimTransfer.Issue)
  deriving DecidableEq

def assess [DecidableEq P] (e : Death.Event P) (bond : Death.Bond P)
    (book : Discharge.Book String P) (estate : Estate P Item) (cut known : Moment)
    (rule : IdentityRule) : Except AssessmentIssue Result := do
  let amount ← (openingAmount e bond book estate cut known).mapError AssessmentIssue.opening
  (onIdentity bond.key amount rule).mapError AssessmentIssue.identity

theorem identity_cases [DecidableEq P] (key : Death.Key P) (amount : Nat) (reason : String) :
    onIdentity key amount .ordinary = .ok ⟨0,amount,0⟩ ∧
    onIdentity key amount (.byStatute reason) = .ok ⟨amount,0,0⟩ ∧
    onIdentity key amount (.byNature reason) = .ok ⟨amount,0,0⟩ ∧
    (0 < amount → onIdentity key amount .unresolved = .error .merger) := by
  cases amount <;> simp [onIdentity,Account.opening,Account.afterAcquisition,Account.holderBalance,
    Account.byPerformance,bind,Except.bind,pure,Except.pure,throw,MonadExceptOf.throw]

/-- Любой успешный исход целиком учитывает остаток на открытии и не
создаёт записи об исполнении после смерти. -/
theorem accounts_for_opening [DecidableEq P] (key : Death.Key P) (amount : Nat)
    (rule : IdentityRule) (out : Result) (read : onIdentity key amount rule = .ok out) :
    out.remaining + out.byIdentity = amount ∧ out.byPerformanceAfterOpening = 0 := by
  cases rule <;> cases amount <;>
    simp [onIdentity,Account.opening,Account.afterAcquisition,Account.holderBalance,
      Account.byPerformance,bind,Except.bind,pure,Except.pure,throw,MonadExceptOf.throw] at read <;>
    cases read <;> simp

theorem ordinary_after_opening [DecidableEq P] (e : Death.Event P) (bond : Death.Bond P)
    (book : Discharge.Book String P) (estate : Estate P Item) (cut known : Moment) (amount : Nat)
    (opened : openingAmount e bond book estate cut known = .ok amount) :
    assess e bond book estate cut known .ordinary = .ok ⟨0,amount,0⟩ := by
  simp [assess,opened,bind,Except.bind,(identity_cases bond.key amount "").1,Except.mapError]

private def identityRow (e : Death.Event P) (bond : Death.Bond P) (known : Moment) :
    Discharge.Record String P :=
  ⟨bond.key,"ст. 413/наследование/" ++ e.id,e.when,.whole,.decided true known,
    .event (.code "ст. 413 ГК РФ") (.decided true known)⟩

/-- Вывод об обычном совпадении переносится в общую книгу с датой открытия
наследства и датой подтверждения вывода. Платёжный график сохраняется. -/
def recordOrdinary [DecidableEq P] (e : Death.Event P) (bond : Death.Bond P)
    (book : Discharge.Book String P) (estate : Estate P Item) (cut known : Moment) :
    Except AssessmentIssue (Result × Discharge.Book String P) := do
  let result ← assess e bond book estate cut known .ordinary
  return (result,{book with records := identityRow e bond known :: book.records})

/-- Пока нет установленного принятия наследства кредитором, регистрация
совпадения не может дать успешный исход даже при нулевом остатке долга. -/
theorem cannot_register_without_acceptance [DecidableEq P] (e : Death.Event P) (bond : Death.Bond P)
    (b : Discharge.Book String P) (estate : Estate P Item) (cut known : Moment)
    (missing : ∀ h ∈ estate.heirs, h.person = bond.key.creditor → h.accepted.atTime known ≠ some true)
    (out : Result × Discharge.Book String P) :
    recordOrdinary e bond b estate cut known ≠ .ok out := by
  intro posted
  cases opened : openingAmount e bond b estate cut known with
  | error err => simp [recordOrdinary,assess,opened,bind,Except.bind,Except.mapError] at posted
  | ok amount =>
    obtain ⟨_,_,stamp,cap,heirs,_,seen,_⟩ := opening_facts e bond b estate cut known amount opened
    let h : StatutoryDebt.HeirFact P := ⟨bond.key.creditor,.decided true stamp,some cap⟩
    exact missing h (by rw [heirs]; exact .head []) rfl (by simp [h,Evidence.atTime,seen])

private theorem whole_record_zero [DecidableEq P] (b : Discharge.Book String P) (e : Death.Event P)
    (bond : Death.Bond P) (stamp cut known : Moment)
    (mem : identityRow e bond stamp ∈ b.records)
    (reached : cut.before e.when = false) (proved : known.before stamp = false)
    (amount : Nat) (balance : b.remaining bond.key cut known = .ok amount) : amount = 0 := by
  cases found : b.findDuty bond.key with
  | error err => simp [Discharge.Book.remaining,found,bind,Except.bind] at balance
  | ok d =>
    cases hist : b.history bond.key cut known with
    | error err => simp [Discharge.Book.remaining,found,hist,bind,Except.bind] at balance
    | ok c =>
      obtain ⟨part,range,applied⟩ := b.history_records_confirmed _ d _ _ c found hist
        (identityRow e bond stamp) mem rfl reached
      have yes := applied (by simp [identityRow,Discharge.Ground.applies,Evidence.atTime,proved,Delay.together])
      obtain ⟨x,hx,ref,_,date,sectionEq,_,confirmed⟩ := yes
      change d.range .whole = .ok part at range
      cases pos : c.position part cut known with
      | error err => simp [Discharge.Book.remaining,found,hist,range,pos,bind,Except.bind] at balance
      | ok v =>
        have same := congrArg (fun (h : Delay.Case String P) => h.schedule.ref)
          (b.history_preserves_facts _ d _ _ c found hist).2
        have zero := OpenPartsConsistency.confirmed_cover_zero c part cut known .atEvent false v pos (by
          intro u lo hi
          refine ⟨x,hx,⟨ref.trans same.symm,?_,confirmed⟩,?_⟩
          · simp [date,identityRow,Delay.Side.reached,reached]
          · simp [sectionEq,Subsidiary.Portion.has,lo,hi])
        simpa [Discharge.Book.remaining,found,hist,range,pos,bind,Except.bind,pure,Except.pure,zero] using balance.symm

/-- После регистрации и подтверждения совпадения любое успешное чтение
остатка в общей книге даёт ноль. Ошибки истории остаются видимыми. -/
theorem recorded_remaining [DecidableEq P] (e : Death.Event P) (bond : Death.Bond P)
    (b next : Discharge.Book String P) (estate : Estate P Item) (atDay stamp cut known : Moment)
    (out : Result) (posted : recordOrdinary e bond b estate atDay stamp = .ok (out,next))
    (reached : cut.before e.when = false) (proved : known.before stamp = false)
    (amount : Nat) (read : next.remaining bond.key cut known = .ok amount) : amount = 0 := by
  cases assessment : assess e bond b estate atDay stamp .ordinary with
  | error err => simp [recordOrdinary,assessment,bind,Except.bind] at posted
  | ok result =>
    cases (by simpa [recordOrdinary,assessment,bind,Except.bind,pure,Except.pure] using posted :
      result = out ∧ {b with records := identityRow e bond stamp :: b.records} = next) with
    | intro _ same =>
      subst next
      exact whole_record_zero {b with records := identityRow e bond stamp :: b.records}
        e bond stamp cut known (.head _) reached proved amount read

private def t (day : Nat) : Moment := ⟨day,0⟩
private def key : Death.Key String := ⟨"заём","возврат","заёмщик","кредитор"⟩
private def loanBook (paid : Nat) : Discharge.Book String String :=
  let ref := Damages.Ref.mk key.contract key.duty "просрочка" key.debtor key.creditor (t 5)
  {duties := [⟨{schedule := ⟨ref,t 1,100,[⟨t 5,100⟩],[⟨t 8,paid⟩],t 40⟩},true⟩]}
private def book := loanBook 30
private def yes (day : Nat) := Evidence.decided true (t day)
private def dies (who : String) : Death.Event String := ⟨"открытие",who,t 12,yes 12⟩
private def bond (side : Death.Side) : Death.Bond String :=
  ⟨key,side,.decided false (t 1),.decided false (t 1)⟩
private def estate (cap : Nat) : Estate String String :=
  {identified := yes 15,heirs := [⟨key.creditor,yes 15,some cap⟩]}

/-- Из 100 при жизни уплачено 30. В обоих направлениях наследования
обычное совпадение устраняет остаток 70. До подтверждения принятия и при
недостаточном наследственном пределе реконструкция оставляет вопрос открытым. -/
theorem mirror_example :
    let run := fun cap known rule => assess (dies key.debtor) (bond .debtor) book (estate cap) (t 12) (t known) rule
    run 100 15 .ordinary = .ok ⟨0,70,0⟩ ∧
    run 100 14 .ordinary = .error (.opening .evidence) ∧
    run 60 15 .ordinary = .error (.opening .scope) ∧
    run 100 15 .unresolved = .error (.identity .merger) ∧
    (dies key.creditor).creditorClaims (bond .creditor) book "RUB"
      [⟨"всё",key.debtor,.whole,yes 15⟩] true [] (t 12) (t 15) (fun _ n => n) = .ok [] := by
  repeat' first | apply And.intro | rfl

/-- В том же деле читаются четыре среза общей книги и отдельная ведомость
исполнения. Оплата 30 остаётся единственным платежом. -/
theorem recorded_example :
    (do
      let (out,next) ← recordOrdinary (dies key.debtor) (bond .debtor) book (estate 100) (t 12) (t 15)
      let read := fun day => (next.remaining key (t day) (t 20)).mapError
        (fun why => AssessmentIssue.opening (.history why))
      let original ← read 7
      let paid ← read 10
      let atDeath ← read 12
      let later ← read 19
      let cash ← (next.performanceCredits key .whole (t 19) (t 20)).mapError
        (fun why => AssessmentIssue.opening (.history why))
      return (out,original,paid,atDeath,later,cash.map (fun (x : Delay.Entry) => (x.when,x.amount)))) =
      .ok (⟨0,70,0⟩,100,70,0,0,[(t 8,30)]) := by rfl

/-- Один срез на день смерти читается с разными датами знания. На раннюю
дату спор об основании прекращения существенен. После подтверждения
принятия кредитором остаток нулевой; при принятии другим лицом сохраняется
адресованное ему требование на 70. -/
theorem knowledge_example :
    let death := dies key.debtor
    let duty := bond .debtor
    let creditorEstate := estate 100
    let otherEstate := {creditorEstate with heirs := [⟨"иной наследник",yes 15,some 100⟩]}
    (recordOrdinary death duty book creditorEstate (t 12) (t 15)).map (fun p =>
      (p.2.remaining key (t 12) (t 14),p.2.remaining key (t 12) (t 15))) =
        .ok (.error (.factNeeded ("ст. 413/наследование/" ++ death.id)),.ok 0) ∧
    (death.debtorBalance duty book otherEstate "RUB" (t 12) (t 15) (fun _ n => n)).map
      (fun r => r.claims.map (fun x => (x.debtor,x.creditor,x.content))) =
        .ok [("иной наследник",key.creditor,.perform 70)] := by
  exact ⟨rfl,rfl⟩

/-- Если весь долг исполнен при жизни, неизвестность об основании
совпадения не влияет на остаток и не создаёт повторного исполнения. -/
theorem prior_full_payment_example :
    let death := dies key.debtor
    let run := recordOrdinary death (bond .debtor) (loanBook 100) (estate 100) (t 12) (t 15)
    run.map (fun p => (p.1,p.2.remaining key (t 12) (t 14),
      (p.2.performanceCredits key .whole (t 12) (t 14)).map
        (fun rows => rows.map (fun x => (x.when,x.amount))))) =
      .ok (⟨0,0,0⟩,.ok 0,.ok [(t 8,100)]) := by rfl

/-- Остаток займа 70 и расходы по другим долгам укладываются в один
предел 100. Повтор выписки учитывается один раз. При недостатке предела
квалификация совпадения остаётся открытой. -/
theorem competing_estate_payments_example :
    let death := dies key.debtor
    let row : Entry String (String × Nat) := ⟨death.id,"другой долг",t 16,(key.creditor,30)⟩
    let later : Entry String (String × Nat) := ⟨death.id,"следующий долг",t 18,(key.creditor,1)⟩
    let account := fun rows => {(estate 100) with otherEstatePayments := rows}
    let facts := account [later,row,{row with right := "чужое наследство",event := (key.creditor,99)},row]
    let read := fun atDay est => assess death (bond .debtor) book est (t atDay) (t 20) .ordinary
    otherUsed death key.creditor facts (t 15) = .ok 0 ∧
      otherUsed death key.creditor facts (t 17) = .ok 30 ∧
      read 17 facts = .ok ⟨0,70,0⟩ ∧
      otherUsed death key.creditor facts (t 18) = .ok 31 ∧
      read 18 facts = .error (.opening .scope) ∧
      (recordOrdinary death (bond .debtor) book facts (t 17) (t 17)).map
        (fun p => p.2.remaining key (t 18) (t 20)) = .ok (.ok 0) ∧
      read 17 (account [row,{row with event := (key.creditor,31)}]) =
        .error (.opening (.debt (.ledger .conflict))) ∧
      read 17 (account [{row with event := ("другое лицо",30)}]) = .error (.opening .scope) ∧
      read 17 (account [{row with event := (key.creditor,101)}]) = .error (.opening (.debt .capacity)) := by
  repeat' first | apply And.intro | rfl

end Obligations.Audit.SoleHeirIdentity
