import Audit.CourtAwardHistory
import Audit.SecurityFundCompetition

namespace Obligations.Audit.CourtFundBalance
open Consistency SecurityPayment SecurityFundCompetition CourtOffsetConsistency CourtAwardRange
open PenaltyConsistency
variable [DecidableEq K] [DecidableEq P]

/-- Сверка открывающей выписки по обеспечению с расчётом за один
установленный эпизод. Оба остатка уже учитывают прежние платежи. -/
structure Matched (source : K → Option (Damages.Ref K P)) (f : Damages.File K P) (t : Terms K P) (d e : DebtAccount K P)
    (p loss : Nat) : Prop where
  firstSource : source d.debt.id = some f.ref
  secondSource : source e.debt.id = some f.ref
  distinct : d.debt.id ≠ e.debt.id
  penalty : d.debt.basis = .penalty
  damages : e.debt.basis = .loss
  giver : t.giver = f.ref.debtor
  holder : t.holder = f.ref.creditor
  currency : t.asset = .money f.market.currency
  firstEligible : eligibleDebt t d.debt = true
  secondEligible : eligibleDebt t e.debt = true
  firstBalance : d.remaining = p
  secondBalance : e.remaining = loss

/-- Последующие списания не входят в предшествующий расчёт убытков.
Предел каждого распоряжения допускает списание всего созревшего остатка. -/
theorem posted (a : Assessment CourtHistory Penalty.MinimumUnitReading)
    (h : OffsetDamagesConsistency.History K P) (n p loss : Nat)
    (award : fits a h (.settled n p loss))
    (s : State K P) (t : Terms K P) (d e : DebtAccount K P)
    (source : K → Option (Damages.Ref K P)) (matched : Matched source h.file t d e p loss)
    (first : SecurityFundDischarge.dischargeModel.admissible (assessment s t d p a.cut a.knownThrough))
    (second : SecurityFundDischarge.dischargeModel.admissible (assessment s t e loss a.cut a.knownThrough)) :
    let mid := s.applyCredit t d.debt.id p
    let final := ledger s t d e p loss
    ∃ x y b c, Composition.Witness SecurityFundDischarge.dischargeModel
        (assessment s t d p a.cut a.knownThrough) (mid,x) ∧
      Composition.Witness SecurityFundDischarge.dischargeModel
        (assessment mid t e loss a.cut a.knownThrough) (final,y) ∧
      final.debts.lookup d.debt.id = some b ∧ final.debts.lookup e.debt.id = some c ∧
      b.remaining + c.remaining = max n h.loss.net -
        (Damages.sumCredits h.penalties .paidPenalty + Damages.sumCredits h.damages .paidDamages) - s.fund.held ∧
      final.fund.used = s.fund.used + min s.fund.held (p+loss) := by
  obtain ⟨x,y,hx,hy⟩ := joint_postings s t d e p loss _ _ matched.distinct first second
  obtain ⟨b,c,hb,hc,db,dc,_,_,_,used⟩ := ledger_exact s t d e p loss first.1.1.1 second.1.1.1
    matched.distinct first.1.1.2.2 second.1.1.2.2
  simp only [demand,matched.firstEligible,matched.secondEligible,if_true,
    matched.firstBalance,matched.secondBalance,Nat.min_self] at db dc used
  have drawn := shares_total s.fund.held p loss
  have total := settled_total a h award
  exact ⟨x,y,b,c,hx,hy,hb,hc,by omega,by omega⟩

/-- Вход из дела с уже внесённым судебным решением. Возвращает суммы
присуждения и двух остатков только после сверки тарифа, эпизода и выписок. -/
def filedAmounts (hearing : Hearing K P) (terms : TariffFile K P)
    (h : OffsetDamagesConsistency.History K P) (source : K → Option (Damages.Ref K P))
    (t : Terms K P) (d e : DebtAccount K P) : Except (Damages.Issue K) (Nat × Nat × Nat) := do
  let n ← hearing.readWithTariff terms h.file
  let (penalty,damages) := balances hearing.assessment h n
  let p ← penalty
  let loss ← damages
  if source d.debt.id != some h.file.ref || source e.debt.id != some h.file.ref ||
      d.debt.id == e.debt.id || d.debt.basis != .penalty || e.debt.basis != .loss ||
      t.giver != h.file.ref.debtor || t.holder != h.file.ref.creditor ||
      t.asset != .money h.file.market.currency || !eligibleDebt t d.debt || !eligibleDebt t e.debt ||
      d.remaining != p || e.remaining != loss then throw .scope
  return (n,p,loss)

theorem filed_sound (hearing : Hearing K P) (terms : TariffFile K P)
    (h : OffsetDamagesConsistency.History K P) (source : K → Option (Damages.Ref K P))
    (t : Terms K P) (d e : DebtAccount K P)
    (incident : PenaltyConsistency.model.admissible (hearing.tariffAssessment terms))
    (valid : court.admissible hearing.assessment)
    (records : (OffsetDamagesConsistency.model K P).admissible (settlement hearing.assessment h 0))
    (ok : filedAmounts hearing terms h source t d e = .ok (n,p,loss)) :
    Composition.Witness PenaltyConsistency.model (hearing.tariffAssessment terms)
        (some hearing.assessment.history.accrued) ∧ fits hearing.assessment h (.settled n p loss) ∧
      Matched source h.file t d e p loss := by
  cases tariff : hearing.readWithTariff terms h.file with
  | error err => simp [filedAmounts,tariff,bind,Except.bind] at ok
  | ok award =>
    obtain ⟨tariffWitness,x,y,joint⟩ := tariff_filed_joint hearing terms h incident valid records tariff
    have result := ((settled_exact hearing.assessment h valid records award x y).mp joint).2
    simp only [filedAmounts,tariff,result,bind,Except.bind] at ok
    split at ok
    · contradiction
    · rename_i checks
      simp only [pure,Except.pure,Except.ok.injEq,Prod.mk.injEq] at ok
      obtain ⟨rfl,rfl,rfl⟩ := ok
      simp at checks
      exact ⟨tariffWitness,joint,by constructor <;> simp_all⟩

/-- Весь диапазон совокупных денежных остатков после использования фонда.
Числовая ветвь применима только к определённому интервалу присуждений. -/
theorem totals_after_fund (a : Assessment CourtHistory Penalty.MinimumUnitReading)
    (h : OffsetDamagesConsistency.History K P) (valid : court.admissible a)
    (records : (OffsetDamagesConsistency.model K P).admissible (settlement a h 0))
    (span : awards a.history.accrued.amount a.history.floor a.reading = .interval lo hi)
    (held result : Nat) :
    let paid := Damages.sumCredits h.penalties .paidPenalty + Damages.sumCredits h.damages .paidDamages
    (∃ n p d, fits a h (.settled n p d) ∧ p+d-held = result) ↔
      max lo h.loss.net - paid - held ≤ result ∧ result ≤ max hi h.loss.net - paid - held := by
  dsimp only
  constructor
  · rintro ⟨n,p,d,w,rfl⟩
    have := (totals_exact a h valid records span (p+d)).mp ⟨n,p,d,w,rfl⟩
    omega
  · intro bounds
    let paid := Damages.sumCredits h.penalties .paidPenalty + Damages.sumCredits h.damages .paidDamages
    let lower := max lo h.loss.net - paid
    let upper := max hi h.loss.net - paid
    change lower-held ≤ result ∧ result ≤ upper-held at bounds
    obtain ⟨candidate,w⟩ := court_realizable a valid
    have live := (awards_exact a valid _).mpr w
    rw [span] at live
    have sorted : lo ≤ hi := by
      cases candidate with
      | none => contradiction
      | some v => exact Nat.le_trans live.1 live.2
    have ordered : lower ≤ upper := by dsimp [lower,upper]; omega
    let pre := max lower (if result = 0 then 0 else result + held)
    have between : lower ≤ pre ∧ pre ≤ upper := by dsimp [pre]; split <;> omega
    have projects : pre - held = result := by dsimp [pre]; split <;> omega
    obtain ⟨n,p,d,joint,sum⟩ := (totals_exact a h valid records span pre).mpr between
    exact ⟨n,p,d,joint,by rw [sum,projects]⟩

section Examples
open CourtAwardHistory.Examples

private def sample (episode : String) (openPenalty : Nat) := do
  let snapshot := afterDecision 12 16
  let h := {hearing with assessment := {hearing.assessment with cut := snapshot.cut, knownThrough := snapshot.knownThrough}}
  let ref := snapshot.ledger.file.ref
  let source (id : String) := if id = "убытки" then some {ref with episode} else some ref
  let t : Terms String String := {id := "фонд",giver := ref.debtor,holder := ref.creditor, asset := .money "рубль",starts := ⟨0,0⟩,initial := 14,rules := []}
  let debts := Debt.ofCompensation "пеня" "убытки" "рубль" ref.debtor ref.creditor ⟨openPenalty,4⟩
  let d : DebtAccount String String := {debt := debts.1}
  let e : DebtAccount String String := {debt := debts.2}
  let (award,p,loss) ← filedAmounts h terms snapshot.ledger source t d e
  let s : State String String := {fund := {received := 14,held := 14},debts := [("пеня",d),("убытки",e)]}
  let final := ledger s t d e p loss
  return (award,final.fund.used,(final.debts.lookup "пеня").map DebtAccount.remaining,
    (final.debts.lookup "убытки").map DebtAccount.remaining)

example : sample "просрочка" 12 = .ok (12,14,some 0,some 2) ∧
    sample "порча" 12 = .error .scope ∧ sample "просрочка" 40 = .error .scope := ⟨rfl,rfl,rfl⟩

end Examples
end Obligations.Audit.CourtFundBalance
