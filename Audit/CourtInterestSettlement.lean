import Audit.CourtArchiveRealization
import Audit.DefaultInterestConsistency

namespace Obligations.Audit.CourtInterestSettlement
open Damages Damages.PenaltyRecovery CourtOffsetConsistency CourtCappedAward

structure AmountsDue where
  interest : Nat
  penalty : Nat
  damages : Nat
  deriving DecidableEq

/-- Избыток платежа по процентам после зачёта между неустойкой и убытками
погашает сначала убытки. Обратный избыток погашает остаток процентов. -/
def allocate (due paid : AmountsDue) : AmountsDue :=
  let fine := due.penalty - paid.penalty - (paid.damages - due.damages)
  let loss := due.damages - paid.damages - (paid.penalty - due.penalty)
  let excess := paid.interest - due.interest
  ⟨due.interest - paid.interest - (paid.damages + paid.penalty - due.damages - due.penalty),
    fine - (excess - loss),loss - excess⟩

def AmountsDue.total (a : AmountsDue) := a.interest + a.penalty + a.damages

theorem conservation (due paid : AmountsDue) :
    (allocate due paid).total = due.total - paid.total := by
  simp only [allocate,AmountsDue.total]
  omega

variable {K P : Type} [DecidableEq K] [DecidableEq P]

private theorem balance_eq (f : File K P) (own other : Credit K) (due extra : Nat)
    (pay cover : List (Receipt K P)) (cut known : Surety.Moment)
    (one : f.entries cut known (· == own) = .ok pay)
    (two : f.entries cut known (· == other) = .ok cover)
    (limit : Nat → Except (Issue K) Nat)
    (available : ∃ n, limit (sumCredits cover other) = .ok n ∧
      min (sumCredits cover other) n = min (sumCredits cover other) extra) :
    balance f .offset own other (.ok due) limit cut known =
      .ok (due - sumCredits pay own - (sumCredits cover other - extra)) := by
  obtain ⟨n,value,sufficient⟩ := available
  simp [balance,one,two,value,bind,Except.bind,pure,Except.pure,Penalty.DamagesRule.remaining]
  repeat' first | split | apply congrArg Except.ok | rfl | omega

private theorem gross_eq (h : Hearing K P) (f : File K P) (ledger : Ledger h f)
    (fine interest cap : Nat)
    (bounded : ∀ x ≤ max 1 ledger.loss.net, f.boundedDamages x h.assessment.cut h.assessment.knownThrough = .ok (min x cap))
    (paid : Option Nat) :
    grossDamages f (.ok true) .offset (.ok fine) h.assessment.cut h.assessment.knownThrough (.ok interest) paid =
      .ok (paid.elim (min (ledger.loss.net-interest-fine) cap) (min (min (ledger.loss.net-interest-fine) cap))) := by
  have restored (pick : Credit K → Bool) (eq : ∀ v, pick v = (v matches .restored _)) :
      f.entries h.assessment.cut h.assessment.knownThrough pick = .ok ledger.restored := by
    have same : pick = (fun v => v matches .restored _) := funext eq
    rw [same]
    exact ledger.rests
  unfold grossDamages
  simp (disch := intro v; cases v <;> rfl) only [restored]
  have probe := bounded 1 (Nat.le_max_left ..)
  cases cap with
  | zero => cases paid <;> simp [grossDamages,probe,pure,Except.pure,bind,Except.bind,Except.toOption,Option.elim]
  | succ k =>
    have one : min 1 (k+1) = 1 := by omega
    by_cases zero : ledger.loss.net = 0 <;> by_cases covered : ledger.loss.net ≤ interest <;> cases paid <;>
      simp (disch := omega) [grossDamages,probe,bounded,ledger.rests,ledger.assessed,zero,one,pure,Except.pure,bind,Except.bind,Except.toOption,
        Except.map,Option.elim,show 0 < ledger.loss.net-interest ↔ interest < ledger.loss.net by omega,
        Nat.lt_of_not_ge,covered] <;> repeat' first | split | apply congrArg Except.ok | omega

theorem settlement_of_gross (h : Hearing K P) (f : File K P) (ledger : Ledger h f)
    (interestRows : List (Receipt K P)) (fine interest extra : Nat)
    (gross : ∀ paid : Option Nat, grossDamages f (.ok true) .offset (.ok fine) h.assessment.cut
      h.assessment.knownThrough (.ok interest) paid = .ok (paid.elim extra (min extra)))
    (receipts : f.entries h.assessment.cut h.assessment.knownThrough (· == .paidInterest395) = .ok interestRows) :
      let paid : AmountsDue := ⟨sumCredits interestRows .paidInterest395,sumCredits ledger.penalties .paidPenalty,
      sumCredits ledger.damages .paidDamages⟩
    let expected := allocate ⟨interest,fine,extra⟩ paid
    let report := settleAmounts f (.ok true) .offset (.ok fine) (.ok interest) h.assessment.cut h.assessment.knownThrough true
    report.interest = .ok expected.interest ∧ report.penalty = .ok expected.penalty ∧ report.damages = .ok expected.damages := by
  let paidI := sumCredits interestRows .paidInterest395
  let loss := fun paid => grossDamages f (.ok true) .offset (.ok fine) h.assessment.cut h.assessment.knownThrough (.ok interest) paid
  have readP := balance_eq f .paidPenalty .paidDamages fine extra _ _ _ _ ledger.fines ledger.payments (fun x => loss (some x))
    ⟨_,gross _,by dsimp only [Option.elim]; omega⟩
  have readD := balance_eq f .paidDamages .paidPenalty extra fine _ _ _ _ ledger.payments ledger.fines (fun _ => .ok fine)
    ⟨_,rfl,rfl⟩
  have upper := DefaultInterestConsistency.entries_credit_bound f _ _ _ _ .paidInterest395 receipts
  let raw := sumCredits (f.receipts.filter (fun r => r.ref == f.ref && !h.assessment.cut.before r.when)) .paidInterest395
  change paidI ≤ raw at upper
  have excess : (if raw = 0 then Except.ok 0 else if raw ≤ interest then Except.ok 0 else Except.ok (paidI-interest) :
      Except (Issue K) Nat) = .ok (paidI-interest) := by
    split <;> first | split <;> apply congrArg Except.ok <;> omega | apply congrArg Except.ok <;> omega
  dsimp only [loss] at readP
  simp only [gross,Option.elim] at readP
  dsimp only [raw,paidI] at excess
  simp only [settleAmounts,Id.run,Bool.not_true, Bool.false_eq_true,if_false,if_true,
    show (Penalty.DamagesRule.offset == .chooseLoss) = false by decide, beq_self_eq_true,
    readP,gross,Option.elim,readD,receipts,ledger.fines,ledger.payments,Except.map,
    bind,Except.bind,pure,Except.pure,Except.toOption,Option.any,allocate,beq_iff_eq,Bool.true_and,decide_eq_true_eq,excess]
  generalize sumCredits ledger.damages .paidDamages = pd
  generalize sumCredits ledger.penalties .paidPenalty = pp
  generalize sumCredits interestRows .paidInterest395 = pi
  constructor
  · repeat' first | split | apply congrArg Except.ok | rfl | omega
  · constructor <;> repeat' first | split | apply congrArg Except.ok | rfl | omega

theorem settlement (h : Hearing K P) (f : File K P) (ledger : Ledger h f)
    (interestRows : List (Receipt K P)) (fine interest cap : Nat)
    (bounded : ∀ x ≤ max 1 ledger.loss.net, f.boundedDamages x h.assessment.cut h.assessment.knownThrough = .ok (min x cap))
    (receipts : f.entries h.assessment.cut h.assessment.knownThrough (· == .paidInterest395) = .ok interestRows) :
    let extra := min (ledger.loss.net-interest-fine) cap
    let paid : AmountsDue := ⟨sumCredits interestRows .paidInterest395,sumCredits ledger.penalties .paidPenalty,
      sumCredits ledger.damages .paidDamages⟩
    let expected := allocate ⟨interest,fine,extra⟩ paid
    let report := settleAmounts f (.ok true) .offset (.ok fine) (.ok interest) h.assessment.cut h.assessment.knownThrough true
    report.interest = .ok expected.interest ∧ report.penalty = .ok expected.penalty ∧ report.damages = .ok expected.damages := by
  exact settlement_of_gross h f ledger interestRows fine interest _
    (gross_eq h f ledger fine interest cap bounded) receipts

/-- Ветвь совместного взыскания использует цену процентов после судебной
оценки и одну сумму неустойки за тот же эпизод. -/
def jointBalances (h : Hearing K P) (f : File K P) (fine : Nat)
    (account : DefaultInterest.Account K P) (pricing : DefaultInterest.Pricing K P)
    (relation : DefaultInterest.Arrangement K P) : Except (DefaultInterest.Issue K) AmountsDue := do
  if relation.ref != f.ref then throw .scope
  if relation.mode != .together || relation.applies.atTime h.assessment.knownThrough != some true then throw .penaltyTerms
  let price ← account.price f pricing h.assessment.cut h.assessment.knownThrough
  let report := settleAmounts f (.ok true) .offset (.ok fine) (.ok price.awarded)
    h.assessment.cut h.assessment.knownThrough true
  return ⟨← report.interest.mapError DefaultInterest.Issue.damages,
    ← report.penalty.mapError DefaultInterest.Issue.damages,← report.damages.mapError DefaultInterest.Issue.damages⟩

def filedBalances (h : Hearing K P) (terms : TariffFile K P) (f : File K P)
    (account : DefaultInterest.Account K P) (pricing : DefaultInterest.Pricing K P)
    (relation : DefaultInterest.Arrangement K P) : Except (DefaultInterest.Issue K) AmountsDue := do
  let fine ← (h.readWithTariff terms f).mapError DefaultInterest.Issue.damages
  (CourtAwardEvidence.checkFacts h terms).mapError DefaultInterest.Issue.damages
  jointBalances h f fine account pricing relation

structure InterestLedger (h : Hearing K P) (f : File K P) (account : DefaultInterest.Account K P)
    (pricing : DefaultInterest.Pricing K P) (relation : DefaultInterest.Arrangement K P) extends Ledger h f where
  rows : List (Receipt K P)
  price : DefaultInterest.Priced
  cap : Nat
  same : relation.ref = f.ref
  mode : relation.mode = .together
  inForce : relation.applies.atTime h.assessment.knownThrough = some true
  priced : account.price f pricing h.assessment.cut h.assessment.knownThrough = .ok price
  bound : f.boundedDamages (max 1 loss.net) h.assessment.cut h.assessment.knownThrough = .ok cap
  receipts : f.entries h.assessment.cut h.assessment.knownThrough (· == .paidInterest395) = .ok rows

variable {h : Hearing K P} {f : File K P} {a : DefaultInterest.Account K P}
  {p : DefaultInterest.Pricing K P} {r : DefaultInterest.Arrangement K P}

def InterestLedger.predicted (l : InterestLedger h f a p r) (n : Nat) :=
  allocate ⟨l.price.awarded,n,min (l.loss.net-l.price.awarded-n) l.cap⟩
    ⟨sumCredits l.rows .paidInterest395,sumCredits l.penalties .paidPenalty,sumCredits l.damages .paidDamages⟩

theorem ledger_exact (l : InterestLedger h f a p r) (n : Nat) :
    jointBalances h f n a p r = .ok (l.predicted n) := by
  obtain ⟨i,fine,d⟩ := settlement h f l.toLedger l.rows n l.price.awarded l.cap
    (fun _ smaller => DamageBoundRestriction.file _ _ _ smaller l.bound) l.receipts
  simp [jointBalances,l.same,l.mode,l.inForce,l.priced,i,fine,d,InterestLedger.predicted,
    bind,Except.bind,pure,Except.pure,Except.mapError]

theorem filed_joint (h : Hearing K P) (terms : TariffFile K P) (f : File K P) (e : Evidence h terms f fine)
    (account : DefaultInterest.Account K P) (pricing : DefaultInterest.Pricing K P)
    (relation : DefaultInterest.Arrangement K P) (same : relation.ref = f.ref)
    (mode : relation.mode = .together) (inForce : relation.applies.atTime h.assessment.knownThrough = some true)
    (priced : account.price f pricing h.assessment.cut h.assessment.knownThrough = .ok price)
    (bound : f.boundedDamages (max 1 e.loss.net) h.assessment.cut h.assessment.knownThrough = .ok cap)
    (receipts : f.entries h.assessment.cut h.assessment.knownThrough (· == .paidInterest395) = .ok interestRows) :
    let extra := min (e.loss.net-price.awarded-fine) cap
    let paid : AmountsDue := ⟨sumCredits interestRows .paidInterest395,sumCredits e.penalties .paidPenalty,
      sumCredits e.damages .paidDamages⟩
    Consistency.Composition.Witness PenaltyConsistency.model (h.tariffAssessment terms) (some h.assessment.history.accrued) ∧
    Consistency.Composition.Witness PenaltyConsistency.court h.assessment (some fine) ∧
    ∃ amounts, filedBalances h terms f account pricing relation = .ok amounts ∧
      amounts = allocate ⟨price.awarded,fine,extra⟩ paid ∧
      amounts.total = price.awarded + fine + extra - paid.total := by
  have filed := e.filed
  obtain ⟨incident,courtValid⟩ := (CourtAwardEvidence.facts_exact ..).mp e.facts
  cases checked : h.checkTariff terms f with
  | error err => simp [Hearing.readWithTariff,checked,bind,Except.bind] at filed
  | ok unit =>
    have tariff := tariff_witness h terms f incident checked
    have accepted : h.readFiled f = .ok fine := by simpa [Hearing.readWithTariff,checked,bind,Except.bind] using filed
    have court := filed_witness h f courtValid accepted
    let l : InterestLedger h f account pricing relation :=
      ⟨e.toLedger,interestRows,price,cap,same,mode,inForce,priced,bound,receipts⟩
    refine ⟨tariff,court,l.predicted fine,?_,rfl,conservation _ _⟩
    simpa [filedBalances,e.filed,e.facts,Except.mapError,pure,Except.pure,bind,Except.bind] using ledger_exact l fine

/-- Общая числовая ветвь архива за любое число дат. Право на выбранное
присуждение проверяется по судебному делу. При совместном взыскании все
три остатка для него вычисляются заново из ведомости соответствующей даты. -/
theorem archive_extension (h : Hearing K P) (terms : TariffFile K P) (file : File K P)
    (dates : List CourtAwardParagraphs.Observation) (checks : CourtArchiveRealization.Checked h terms file dates)
    (account : DefaultInterest.Account K P) (pricing : DefaultInterest.Pricing K P)
    (relation : DefaultInterest.Arrangement K P)
    (ledgers : ∀ s ∈ dates, InterestLedger ((s.fromFile file).view h) (s.fromFile file).file account pricing relation)
    (allowed : (CourtArchiveRealization.courtRange h).admits (some n))
    (filed : ∀ record, CourtArchiveRealization.visible file dates record → some n = some record.decision.awarded) :
    ∃ amounts : Surety.Moment → Surety.Moment → Option AmountsDue, ∀ s, ∀ member : s ∈ dates,
      let c := s.fromFile file
      Consistency.Composition.Witness PenaltyConsistency.model ((c.view h).tariffAssessment terms) (some h.assessment.history.accrued) ∧
      Consistency.Composition.Witness PenaltyConsistency.court (c.view h).assessment (some n) ∧
      amounts s.cut s.known = some ((ledgers s member).predicted n) ∧
      (jointBalances (c.view h) c.file n account pricing relation).toOption = amounts s.cut s.known := by
  obtain ⟨o,chosen,valid⟩ := (CourtArchiveRealization.extends_iff h terms file dates checks _).mpr ⟨allowed,filed⟩
  let balances := fun cut known =>
    let s : CourtAwardParagraphs.Observation := ⟨cut,known,0⟩
    let c := s.fromFile file
    (jointBalances (c.view h) c.file n account pricing relation).toOption
  refine ⟨balances,?_⟩
  intro s member
  obtain ⟨tariff,court,_⟩ := valid.2 s member
  exact ⟨tariff,chosen ▸ court,congrArg Except.toOption (ledger_exact (ledgers s member) n),rfl⟩

open CourtArchiveRealization (Detail)

/-- Отдельные наблюдения совместного взыскания проверяются по трём остаткам.
Двухкомпонентные наблюдения исходного дела остаются в архивной проверке. -/
def checkInterestDetails (h : Hearing K P) (file : File K P) (n : Nat)
    (account : DefaultInterest.Account K P) (pricing : DefaultInterest.Pricing K P)
    (relation : DefaultInterest.Arrangement K P) (observe : Detail → AmountsDue → Bool) :
    List Detail → Except (DefaultInterest.Issue K) Bool
  | [] => .ok true
  | s :: tail => do
    let c := s.toObservation.fromFile file
    let due ← jointBalances (c.view h) c.file n account pricing relation
    let rest ← checkInterestDetails h file n account pricing relation observe tail
    return observe s due && rest

private theorem checkInterestDetails_exact (h : Hearing K P) (file : File K P) (n : Nat)
    (account : DefaultInterest.Account K P) (pricing : DefaultInterest.Pricing K P)
    (relation : DefaultInterest.Arrangement K P) (observe : Detail → AmountsDue → Bool) (details : List Detail) :
    checkInterestDetails h file n account pricing relation observe details = .ok true ↔
      ∀ s ∈ details, ∃ due,
        jointBalances ((s.toObservation.fromFile file).view h) (s.toObservation.fromFile file).file
          n account pricing relation = .ok due ∧ observe s due = true := by
  induction details with
  | nil => simp [checkInterestDetails]
  | cons s tail ih =>
    rw [List.forall_mem_cons,← ih]
    cases first : jointBalances ((s.toObservation.fromFile file).view h) (s.toObservation.fromFile file).file
      n account pricing relation with
    | error err => simp [checkInterestDetails,first,bind,Except.bind]
    | ok due =>
      cases rest : checkInterestDetails h file n account pricing relation observe tail <;>
        simp [checkInterestDetails,first,rest,bind,Except.bind,pure,Except.pure]

/-- Одна сумма решения и одна функция остатков для всех повторных обращений
к одному срезу. Подтверждение требует согласия с наблюдениями обеих ведомостей. -/
theorem detailed_archive_exact (h : Hearing K P) (terms : TariffFile K P) (file : File K P)
    (details : List Detail) (checks : CourtArchiveRealization.Checked h terms file (details.map Detail.toObservation))
    (read : CourtArchiveRealization.reviewDetails h terms file details = .ok result)
    (account : DefaultInterest.Account K P) (pricing : DefaultInterest.Pricing K P)
    (relation : DefaultInterest.Arrangement K P) (observe : Detail → AmountsDue → Bool) (n : Nat) :
    ((n,CourtAwardCandidates.Verdict.confirmed) ∈ result.outcomes ∧
      checkInterestDetails h file n account pricing relation observe details = .ok true) ↔
    ∃ (o : CourtArchiveRealization.Outcome) (balances : Surety.Moment → Surety.Moment → Option AmountsDue), o.choice = some n ∧
      CourtArchiveRealization.fits h terms file (details.map Detail.toObservation) o ∧
      CourtArchiveRealization.matchesTotals o (details.map Detail.toObservation) ∧
      ∀ s ∈ details, (∃ pair, o.balances s.cut s.known = some pair ∧ s.accepts pair = true) ∧
        ∃ due, balances s.cut s.known = some due ∧
          jointBalances ((s.toObservation.fromFile file).view h) (s.toObservation.fromFile file).file
            n account pricing relation = .ok due ∧ observe s due = true := by
  rw [CourtArchiveRealization.reviewDetails_exact h terms file details checks read,
    checkInterestDetails_exact]
  constructor
  · rintro ⟨⟨o,choice,valid,totals,pairs⟩,joint⟩
    let balance := fun cut known =>
      let s : CourtAwardParagraphs.Observation := ⟨cut,known,0⟩
      let c := s.fromFile file
      (jointBalances (c.view h) c.file n account pricing relation).toOption
    refine ⟨o,balance,choice,valid,totals,?_⟩
    intro s hs
    obtain ⟨due,computed,ok⟩ := joint s hs
    exact ⟨pairs s hs,due,congrArg Except.toOption computed,computed,ok⟩
  · rintro ⟨o,_,choice,valid,totals,rows⟩
    refine ⟨⟨o,choice,valid,totals,fun s hs => (rows s hs).1⟩,?_⟩
    intro s hs
    obtain ⟨due,_,computed,ok⟩ := (rows s hs).2
    exact ⟨due,computed,ok⟩

end Obligations.Audit.CourtInterestSettlement
