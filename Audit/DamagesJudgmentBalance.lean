import Audit.ChoiceLossDamages
import Audit.DefaultInterestConsistency
import Audit.ReceiptHistory

namespace Obligations.Audit.DamagesJudgmentBalance
open Consistency Damages
open Surety (Moment)

structure Judgment (K P : Type) where
  ref : Ref K P
  currency : K
  fixedAt : Moment
  unpaid : Nat

private def after (j : Judgment K P) (rows : List (Receipt K P)) :=
  rows.filter (fun row => j.fixedAt.before row.when)

def book [DecidableEq K] (j : Judgment K P) (cut : Moment) (rows : List (Receipt K P)) : Discharge.Book K P :=
  let schedule := ScheduleBalance.receiptSchedule j.ref .paidDamages j.unpaid cut (after j rows)
  {duties := [⟨{schedule},true⟩]}

/-- Исходная присуждённая сумма уже учитывает все поступления до момента
фиксации включительно. Учитываются последующие выплаты по тому же эпизоду. -/
def remaining [DecidableEq K] [DecidableEq P] (j : Judgment K P) (file : File K P) (cut known : Moment) :
    Except (Issue K) Nat := do
  if j.ref != file.ref || j.currency != file.market.currency then throw .scope
  if j.fixedAt.before j.ref.occurred || cut.before j.fixedAt || known.before cut then throw .chronology
  if file.completeThrough.before cut then throw .incomplete
  let rows ← file.entries cut known
  (book j cut rows).remaining (Discharge.Target.ofRef j.ref) cut known

private theorem partition [DecidableEq K] (rows : List (Receipt K P)) (t : Moment) (kind : Credit K) :
    sumCredits (rows.filter (fun r => !t.before r.when)) kind +
      sumCredits (rows.filter (fun r => t.before r.when)) kind = sumCredits rows kind := by
  induction rows with
  | nil => rfl
  | cons r rs ih =>
    cases d : t.before r.when <;> simp only [List.filter,d,Bool.not_false,Bool.not_true,if_true,if_false,
      DefaultInterestConsistency.credit_cons] <;> omega

theorem remaining_exact [DecidableEq K] [DecidableEq P] (j : Judgment K P) (file : File K P) (cut known : Moment)
    (ref : j.ref = file.ref) (currency : j.currency = file.market.currency)
    (formed : j.fixedAt.before j.ref.occurred = false) (order : cut.before j.fixedAt = false)
    (clock : known.before cut = false) (complete : file.completeThrough.before cut = false)
    (entries : file.entries cut known = .ok rows) :
    remaining j file cut known = .ok (j.unpaid - sumCredits (after j rows) .paidDamages) := by
  let sched := ScheduleBalance.receiptSchedule j.ref .paidDamages j.unpaid cut (after j rows)
  have lookup : (book j cut rows).findDuty (Discharge.Target.ofRef j.ref) = .ok ⟨{schedule := sched},true⟩ := by
    simp [book,sched,Discharge.Book.findDuty,Discharge.Duty.target,ScheduleBalance.receiptSchedule,List.filter,pure,Except.pure]
  have balance := ScheduleBalance.receipt_balance j.ref .paidDamages j.unpaid cut known (after j rows)
    (book j cut rows).duties lookup (fun r mem =>
      (ScheduleBalance.accepted_receipt _ _ _ _ _ entries r (List.mem_filter.mp mem).1).2.2) clock
  have onset : j.fixedAt.before file.ref.occurred = false := by simpa [ref] using formed
  simpa [remaining,ref,currency,onset,order,clock,complete,entries,bind,Except.bind] using balance

theorem award_agrees [DecidableEq K] [DecidableEq P] (j : Judgment K P)
    (a : Assessment (FullDamagesConsistency.History K P) Unit)
    (valid : (FullDamagesConsistency.model K P A).admissible a)
    (pay : K → Nat → A) (w : Composition.Witness (FullDamagesConsistency.model K P A) a (loss,balance))
    (ref : j.ref = a.history.file.ref) (currency : j.currency = a.history.file.market.currency)
    (formed : j.fixedAt.before j.ref.occurred = false) (order : a.cut.before j.fixedAt = false)
    (fixed : j.unpaid = loss.net - sumCredits (a.history.entries.filter (fun r => !j.fixedAt.before r.when)) .paidDamages) :
    remaining j a.history.file a.cut a.knownThrough = .ok balance := by
  obtain ⟨complete,entries⟩ := FullDamagesConsistency.file_evidence a valid
  have clock : a.knownThrough.before a.cut = false := valid.2.2.2.2.2.2.2.2.2.1
  rw [remaining_exact j _ _ _ ref currency formed order clock complete entries,fixed]
  rw [FullDamagesConsistency.witness_balance a pay w]
  have parts := partition a.history.entries j.fixedAt .paidDamages
  unfold after
  congr 1
  omega

/-- Две оценки одного эпизода с неизменной чистой потерей и согласованной
историей поступлений до решения. Сумма решения взята из первой оценки. -/
theorem later_balance [DecidableEq K] [DecidableEq P]
    (first later : Assessment (FullDamagesConsistency.History K P) Unit)
    (pay : K → Nat → A) (validFirst : (FullDamagesConsistency.model K P A).admissible first)
    (validLater : (FullDamagesConsistency.model K P A).admissible later)
    (initial : Composition.Witness (FullDamagesConsistency.model K P A) first (earlyLoss,initialBalance))
    (current : Composition.Witness (FullDamagesConsistency.model K P A) later (lateLoss,currentBalance))
    (scope : first.history.file.ref = later.history.file.ref)
    (currency : first.history.file.market.currency = later.history.file.market.currency)
    (order : later.cut.before first.cut = false) (net : earlyLoss.net = lateLoss.net)
    (receipts : sumCredits first.history.entries .paidDamages =
      sumCredits (later.history.entries.filter (fun r => !first.cut.before r.when)) .paidDamages) :
    remaining ⟨first.history.file.ref,first.history.file.market.currency,first.cut,initialBalance⟩
      later.history.file later.cut later.knownThrough = .ok currentBalance := by
  apply award_agrees ⟨first.history.file.ref,first.history.file.market.currency,first.cut,initialBalance⟩ later validLater pay current scope currency _ order
  · rw [FullDamagesConsistency.witness_balance first pay initial,net,receipts]
  · exact validFirst.2.2.2.2.2.2.2.2.1

/-- В двух допустимых оценках по одному делу согласованность квитанций
следует из их проверки на каждую дату. -/
theorem same_file_balance [DecidableEq K] [DecidableEq P]
    (first later : Assessment (FullDamagesConsistency.History K P) Unit)
    (pay : K → Nat → A) (validFirst : (FullDamagesConsistency.model K P A).admissible first)
    (validLater : (FullDamagesConsistency.model K P A).admissible later)
    (initial : Composition.Witness (FullDamagesConsistency.model K P A) first (earlyLoss,initialBalance))
    (current : Composition.Witness (FullDamagesConsistency.model K P A) later (lateLoss,currentBalance))
    (file : first.history.file = later.history.file)
    (order : later.cut.before first.cut = false) (net : earlyLoss.net = lateLoss.net) :
    remaining ⟨first.history.file.ref,first.history.file.market.currency,first.cut,initialBalance⟩
      later.history.file later.cut later.knownThrough = .ok currentBalance := by
  apply later_balance first later pay validFirst validLater initial current
    (congrArg File.ref file) (congrArg (fun f => f.market.currency) file) order net
  have early := (FullDamagesConsistency.file_evidence first validFirst).2
  rw [file] at early
  rw [ReceiptHistory.earlier_entries _ _ _ _ _ order early
    (FullDamagesConsistency.file_evidence later validLater).2]

private theorem unchanged_credit [DecidableEq K] (rows : List (Receipt K P)) (t : Moment) (kind : Credit K)
    (stable : ∀ r ∈ rows, t.before r.when = true → r.credit ≠ kind) :
    sumCredits (rows.filter (fun r => !t.before r.when)) kind = sumCredits rows kind := by
  induction rows with
  | nil => rfl
  | cons r rs ih =>
    have tail := ih (fun x mem => stable x (List.Mem.tail _ mem))
    cases h : t.before r.when
    · simp [List.filter,h,DefaultInterestConsistency.credit_cons,tail]
    · have diff := stable r (List.Mem.head _) h
      simp [List.filter,h,DefaultInterestConsistency.credit_cons,tail,diff]

/-- Одна оценка имущества и упущенной выгоды, две даты выплаты. Когда между
ними не было восстановления имущества, обе модели имеют общий остаток. -/
theorem payment_history_balance [DecidableEq K] [DecidableEq P]
    (h : FullDamagesConsistency.History K P) (early late known : Moment)
    (earlyRows lateRows : List (Receipt K P)) (pay : K → Nat → A)
    (order : late.before early = false)
    (first : (FullDamagesConsistency.model K P A).admissible ⟨{h with entries := earlyRows},early,known,()⟩)
    (second : (FullDamagesConsistency.model K P A).admissible ⟨{h with entries := lateRows},late,known,()⟩)
    (stable : ∀ r ∈ lateRows, early.before r.when = true → r.credit ≠ .restored h.property) :
    ∃ loss b₁ b₂,
      Composition.Witness (FullDamagesConsistency.model K P A) ⟨{h with entries := earlyRows},early,known,()⟩ (loss,b₁) ∧
      Composition.Witness (FullDamagesConsistency.model K P A) ⟨{h with entries := lateRows},late,known,()⟩ (loss,b₂) ∧
      remaining ⟨h.file.ref,h.file.market.currency,early,b₁⟩ h.file late known = .ok b₂ := by
  obtain ⟨⟨l₁,b₁⟩,w₁⟩ := FullDamagesConsistency.damages_realizable _ first
  obtain ⟨⟨l₂,b₂⟩,w₂⟩ := FullDamagesConsistency.damages_realizable _ second
  have earlyEntries : earlyRows = lateRows.filter (fun r => !early.before r.when) :=
    ReceiptHistory.earlier_entries h.file early late known known order
      (FullDamagesConsistency.file_evidence _ first).2 (FullDamagesConsistency.file_evidence _ second).2
  have rest : sumCredits earlyRows (.restored h.property) = sumCredits lateRows (.restored h.property) := by
    rw [earlyEntries,unchanged_credit _ _ _ stable]
  have equal : l₁ = l₂ := by
    have left : l₁ = _ := w₁.1.1
    have right : l₂ = _ := w₂.1.1
    rw [left,right]
    congr 1
    change min h.amount (sumCredits earlyRows _) = min h.amount (sumCredits lateRows _)
    rw [rest]
  subst l₂
  exact ⟨_,_,_,w₁,w₂,same_file_balance _ _ pay first second w₁ w₂ rfl order rfl⟩

/-- Последующее восстановление имущества уменьшает повторную оценку в
пределах ущерба. Книга исполнения фиксированного решения учитывает только
денежные выплаты. Обе величины сопоставлены на одной истории. -/
theorem restoration_balance [DecidableEq K] [DecidableEq P]
    (h : FullDamagesConsistency.History K P) (early late known : Moment)
    (earlyRows lateRows : List (Receipt K P)) (pay : K → Nat → A)
    (order : late.before early = false)
    (first : (FullDamagesConsistency.model K P A).admissible ⟨{h with entries := earlyRows},early,known,()⟩)
    (second : (FullDamagesConsistency.model K P A).admissible ⟨{h with entries := lateRows},late,known,()⟩)
    (initial : Composition.Witness (FullDamagesConsistency.model K P A)
      ⟨{h with entries := earlyRows},early,known,()⟩ (earlyLoss,initialBalance))
    (current : Composition.Witness (FullDamagesConsistency.model K P A)
      ⟨{h with entries := lateRows},late,known,()⟩ (lateLoss,currentBalance)) :
    ∃ fixedBalance,
      remaining ⟨h.file.ref,h.file.market.currency,early,initialBalance⟩ h.file late known = .ok fixedBalance ∧
      currentBalance = fixedBalance - (lateLoss.restored - earlyLoss.restored) ∧
      (currentBalance < fixedBalance ↔ 0 < fixedBalance ∧ earlyLoss.restored < lateLoss.restored) := by
  let j : Judgment K P := ⟨h.file.ref,h.file.market.currency,early,initialBalance⟩
  obtain ⟨complete,entries⟩ := FullDamagesConsistency.file_evidence _ second
  have earlyEntries : earlyRows = lateRows.filter (fun r => !early.before r.when) :=
    ReceiptHistory.earlier_entries h.file early late known known order
      (FullDamagesConsistency.file_evidence _ first).2 entries
  refine ⟨_,remaining_exact j h.file late known rfl rfl first.2.2.2.2.2.2.2.2.1
    order second.2.2.2.2.2.2.2.2.2.1 complete entries,?_⟩
  have cash := partition lateRows early .paidDamages
  have repair := partition lateRows early (.restored h.property)
  rw [← earlyEntries] at cash repair
  have initialNet := FullDamagesConsistency.witness_balance _ pay initial
  have currentNet := FullDamagesConsistency.witness_balance _ pay current
  change initialBalance = earlyLoss.net - sumCredits earlyRows .paidDamages at initialNet
  change currentBalance = lateLoss.net - sumCredits lateRows .paidDamages at currentNet
  have earlyValue : earlyLoss = _ := initial.1.1
  have lateValue : lateLoss = _ := current.1.1
  have accounting (loss : Loss) (rows : List (Receipt K P))
      (value : loss = ⟨h.amount,max h.trading.shortfall h.gain,min h.amount (sumCredits rows (.restored h.property)),0⟩) :
      loss.net + loss.restored = h.amount + max h.trading.shortfall h.gain ∧
      loss.restored = min h.amount (sumCredits rows (.restored h.property)) := by
    subst loss
    simp [Loss.net]
    omega
  obtain ⟨beforeNet,beforeRepair⟩ := accounting _ earlyRows earlyValue
  obtain ⟨afterNet,afterRepair⟩ := accounting _ lateRows lateValue
  have grew : earlyLoss.restored ≤ lateLoss.restored := by
    rw [beforeRepair,afterRepair]
    omega
  clear beforeRepair afterRepair repair
  dsimp only [after,j]
  constructor
  · omega
  · omega

private def judgment : Judgment String String :=
  ⟨⟨"договор","ущерб","гибель","должник","кредитор",⟨10,0⟩⟩,"рубль",⟨17,1⟩,15000⟩

private def receipt (id : String) (when : Moment) (sum : Nat) : Receipt String String :=
  ⟨judgment.ref,id,judgment.currency,when,when,.paidDamages,sum⟩

private def transfer := receipt "перевод" ⟨17,2⟩ 5000

private def ledger (extra : List (Receipt String String)) : File String String :=
  {ref := judgment.ref, market := {place := "Москва", currency := judgment.currency},
   completeThrough := ⟨22,0⟩, heads := [],
   receipts := [receipt "ранний" ⟨14,0⟩ 2000,receipt "при фиксации" ⟨17,1⟩ 1000,transfer] ++ extra}

example : remaining judgment (ledger []) ⟨17,1⟩ ⟨22,0⟩ = .ok 15000 := rfl
example : remaining judgment (ledger [transfer,{transfer with id := "неустойка",credit := .paidCourtAward "акт"}])
    ⟨17,2⟩ ⟨22,0⟩ = .ok 10000 := rfl
example : remaining judgment (ledger [{transfer with amount := 6000}]) ⟨17,2⟩ ⟨22,0⟩ =
    .error (.conflictingEntry "перевод") := rfl
example : remaining judgment (ledger [receipt "остаток" ⟨20,0⟩ 12000]) ⟨20,0⟩ ⟨22,0⟩ = .ok 0 := rfl

private def repairedLedger (repair cash : Nat) : File String String :=
  let event := judgment.ref.occurred
  let known : Moment := ⟨22,0⟩
  let yes := ClaimTransfer.Statutory.Evidence.decided true known
  let row := {receipt "ремонт" ⟨19,0⟩ repair with credit := .restored "имущество"}
  {ledger [row,receipt "доплата" ⟨20,0⟩ cash] with
    heads := [⟨"имущество",event,yes,.actual (.established 18000 known)⟩,
      ⟨"доход",event,yes,.profit yes ⟨0,0,0,0⟩⟩],
    infringerIncome := some ⟨event,yes,.established 0 known⟩}

private def repairAssessment (cut : Moment) : Assessment (FullDamagesConsistency.History String String) Unit :=
  let file := repairedLedger 4000 0
  let known : Moment := ⟨22,0⟩
  let rows := (file.entries cut known).toOption.getD []
  ⟨⟨file,"имущество","доход",18000,⟨0,0,0,0⟩,0,rows⟩,cut,known,()⟩

example : (FullDamagesConsistency.model String String Nat).admissible (repairAssessment judgment.fixedAt) ∧
    (FullDamagesConsistency.model String String Nat).admissible (repairAssessment ⟨20,0⟩) := by
  repeat' first | apply And.intro | decide | rfl

private def compareBalances (repair cash : Nat) := do
  let file := repairedLedger repair cash
  let cut : Moment := ⟨20,0⟩
  let known : Moment := ⟨22,0⟩
  let award ← file.award (some ⟨file.ref,.liable⟩) cut known (fun _ n => n)
  let initial ← file.award (some ⟨file.ref,.liable⟩) judgment.fixedAt known (fun _ n => n)
  return (initial.damages,← remaining {judgment with unpaid := initial.damages} file cut known,award.damages)

example : compareBalances 4000 0 = .ok (15000,10000,6000) := rfl
example : compareBalances 24000 0 = .ok (15000,10000,0) := rfl
example : compareBalances 4000 10000 = .ok (15000,0,0) := rfl

end Obligations.Audit.DamagesJudgmentBalance
