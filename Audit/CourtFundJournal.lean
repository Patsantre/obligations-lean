import Audit.CourtFundBalance

namespace Obligations.Audit.CourtFundJournal
open SecurityPayment CourtFundBalance CourtOffsetConsistency SecurityFundCompetition Consistency
variable [DecidableEq K] [DecidableEq P]

inductive Failure (K : Type) where
  | court (issue : Damages.Issue K)
  | journal (issue : SecurityPayment.Issue)
  | chronology | account | mismatch
  deriving DecidableEq

/-- На срезе сопоставляются весь фонд и все графы двух долгов,
включая прямые платежи и суммы, уже отражённые в выписке. -/
def observation (s : State K P) (first second : K) :=
  (s.fund,s.debts.lookup first,s.debts.lookup second)

def post (opening : State K P) (t : Terms K P) (first second : DebtAccount K P)
    (p loss : Nat) (penaltyFirst : Bool) :=
  if penaltyFirst then ledger opening t first second p loss else ledger opening t second first loss p

def account (s : State K P) (id : K) : Except (Failure K) (DebtAccount K P) := do
  let some d := s.debts.lookup id | throw .account
  if d.debt.id != id || d.inPosition > d.directlyPaid + d.fromFund + d.dischargedOtherwise then throw .account
  return d

/-- Проверяется заявленная очередность на фактических срезах одного
журнала. Допустимая неоднозначность очередности сохраняется. -/
def reconcile (hearing : Hearing K P) (tariff : TariffFile K P)
    (h : OffsetDamagesConsistency.History K P) (source : K → Option (Damages.Ref K P))
    (file : SecurityPayment.File K P) (first second : K) (close : Surety.Moment) :
    Except (Failure K) (Nat × List Bool) := do
  let cut := hearing.assessment.cut
  if !cut.before close then throw .chronology
  let opening ← (file.atTime cut).mapError Failure.journal
  let d ← account opening first
  let e ← account opening second
  let (award,p,loss) ← (filedAmounts hearing tariff h source file.terms d e).mapError Failure.court
  let closing ← (file.atTime close).mapError Failure.journal
  let orders := [true,false].filter fun order =>
    decide (observation (post opening file.terms d e p loss order) first second = observation closing first second)
  if orders.isEmpty then throw .mismatch
  return (award,orders)

theorem orders_exact (hearing : Hearing K P) (tariff : TariffFile K P)
    (h : OffsetDamagesConsistency.History K P) (source : K → Option (Damages.Ref K P))
    (file : SecurityPayment.File K P) (first second : K) (close : Surety.Moment)
    (dated : hearing.assessment.cut.before close = true)
    (start : file.atTime hearing.assessment.cut = .ok s) (finish : file.atTime close = .ok last)
    (one : account s first = .ok d) (two : account s second = .ok e)
    (award : filedAmounts hearing tariff h source file.terms d e = .ok (n,p,loss)) (order : Bool) :
    (∃ orders, reconcile hearing tariff h source file first second close = .ok (n,orders) ∧ order ∈ orders) ↔
      observation (post s file.terms d e p loss order) first second = observation last first second := by
  let check := fun o => decide (observation (post s file.terms d e p loss o) first second = observation last first second)
  let orders := [true,false].filter check
  have membership : order ∈ orders ↔ observation (post s file.terms d e p loss order) first second = observation last first second := by
    cases order <;> simp [orders,check,List.mem_filter,List.mem_cons]
  rw [← membership]
  simp only [reconcile,dated,start,finish,one,two,award,Except.mapError,bind,Except.bind,Bool.not_true,
    Bool.false_eq_true,if_false,pure,Except.pure]
  change (∃ xs, (if orders.isEmpty then _ else Except.ok (n,orders)) = .ok (n,xs) ∧ order ∈ xs) ↔ _
  cases orders with
  | nil => simp [List.isEmpty,throw,MonadExceptOf.throw]
  | cons x xs => simp [List.isEmpty]

private theorem balances_read (opening closing : State K P) (t : Terms K P)
    (d e : DebtAccount K P) (p loss : Nat)
    (hd : opening.debts.lookup d.debt.id = some d) (he : opening.debts.lookup e.debt.id = some e)
    (distinct : d.debt.id ≠ e.debt.id)
    (od : d.inPosition ≤ d.directlyPaid + d.fromFund + d.dischargedOtherwise)
    (oe : e.inPosition ≤ e.directlyPaid + e.fromFund + e.dischargedOtherwise)
    (pd : demand t d p = d.remaining) (pe : demand t e loss = e.remaining)
    (same : observation (ledger opening t d e p loss) d.debt.id e.debt.id =
      observation closing d.debt.id e.debt.id) :
    ∃ b c, closing.debts.lookup d.debt.id = some b ∧ closing.debts.lookup e.debt.id = some c ∧
      b.remaining + c.remaining = d.remaining + e.remaining - opening.fund.held := by
  obtain ⟨b,c,hb,hc,db,dc,_⟩ := ledger_exact opening t d e p loss hd he distinct od oe
  have drawn := shares_total opening.fund.held (demand t d p) (demand t e loss)
  rw [pd,pe] at drawn
  have first := congrArg (fun z => z.2.1) same
  have second := congrArg (fun z => z.2.2) same
  exact ⟨b,c,first.symm.trans hb,second.symm.trans hc,by rw [pd,pe] at db dc; omega⟩

/-- Перенос остатка в судебном деле непосредственно на наблюдаемые счета
закрывающей выписки, в том числе при первоочередном погашении убытков. -/
theorem observed_total (a : Assessment PenaltyConsistency.CourtHistory Penalty.MinimumUnitReading)
    (h : OffsetDamagesConsistency.History K P) (joint : fits a h (.settled n p loss))
    (opening closing : State K P) (t : Terms K P) (d e : DebtAccount K P)
    (matched : Matched source h.file t d e p loss)
    (first : SecurityFundDischarge.dischargeModel.admissible (assessment opening t d p a.cut a.knownThrough))
    (second : SecurityFundDischarge.dischargeModel.admissible (assessment opening t e loss a.cut a.knownThrough))
    (order : Bool) (same : observation (post opening t d e p loss order) d.debt.id e.debt.id =
      observation closing d.debt.id e.debt.id) :
    ∃ b c, closing.debts.lookup d.debt.id = some b ∧ closing.debts.lookup e.debt.id = some c ∧
      b.remaining + c.remaining = max n h.loss.net -
        (Damages.sumCredits h.penalties .paidPenalty + Damages.sumCredits h.damages .paidDamages) - opening.fund.held := by
  have total := settled_total a h joint
  rw [← matched.firstBalance,← matched.secondBalance] at total
  have pd : demand t d p = d.remaining := by simp [demand,matched.firstEligible,matched.firstBalance]
  have pe : demand t e loss = e.remaining := by simp [demand,matched.secondEligible,matched.secondBalance]
  cases order with
  | true =>
    obtain ⟨b,c,hb,hc,bal⟩ := balances_read opening closing t d e p loss first.1.1.1 second.1.1.1
      matched.distinct first.1.1.2.2 second.1.1.2.2 pd pe same
    exact ⟨b,c,hb,hc,by omega⟩
  | false =>
    have swapped := congrArg (fun z => (z.1,z.2.2,z.2.1)) same
    obtain ⟨c,b,hc,hb,bal⟩ := balances_read opening closing t e d loss p second.1.1.1 first.1.1.1
      matched.distinct.symm second.1.1.2.2 first.1.1.2.2 pe pd swapped
    exact ⟨b,c,hb,hc,by omega⟩

private theorem account_checked (s : State K P) (id : K) (d : DebtAccount K P)
    (ok : account s id = .ok d) :
    s.debts.lookup id = some d ∧ d.debt.id = id ∧
      d.inPosition ≤ d.directlyPaid + d.fromFund + d.dischargedOtherwise := by
  cases h : s.debts.lookup id with
  | none => simp [account,h] at ok
  | some b =>
    simp only [account,h] at ok
    split at ok
    · contradiction
    · cases ok
      simp_all

/-- Из результата самой сверки следуют существование обеих выписок,
судебный расчёт по тому же эпизоду и числовой остаток на закрывающую дату. -/
theorem reconcile_sound (hearing : Hearing K P) (tariff : TariffFile K P)
    (h : OffsetDamagesConsistency.History K P) (source : K → Option (Damages.Ref K P))
    (file : SecurityPayment.File K P) (first second : K) (close : Surety.Moment)
    (incident : PenaltyConsistency.model.admissible (hearing.tariffAssessment tariff))
    (valid : PenaltyConsistency.court.admissible hearing.assessment)
    (records : (OffsetDamagesConsistency.model K P).admissible (settlement hearing.assessment h 0))
    (ok : reconcile hearing tariff h source file first second close = .ok (n,orders)) :
    orders ≠ [] ∧ Composition.Witness PenaltyConsistency.model (hearing.tariffAssessment tariff)
      (some hearing.assessment.history.accrued) ∧
    ∃ opening closing p loss b c, file.atTime hearing.assessment.cut = .ok opening ∧
      file.atTime close = .ok closing ∧ fits hearing.assessment h (.settled n p loss) ∧
      closing.debts.lookup first = some b ∧ closing.debts.lookup second = some c ∧
      b.remaining + c.remaining = max n h.loss.net -
        (Damages.sumCredits h.penalties .paidPenalty + Damages.sumCredits h.damages .paidDamages) - opening.fund.held := by
  have original := ok
  cases dated : hearing.assessment.cut.before close with
  | false => simp [reconcile,dated,bind,Except.bind] at ok
  | true =>
    simp only [reconcile,dated,Bool.not_true,Bool.false_eq_true,if_false,pure,Except.pure,bind,Except.bind] at ok
    cases start : file.atTime hearing.assessment.cut with
    | error err => simp [start,Except.mapError,bind,Except.bind] at ok
    | ok opening =>
      cases one : account opening first with
      | error err => simp [start,one,Except.mapError,bind,Except.bind] at ok
      | ok d =>
        cases two : account opening second with
        | error err => simp [start,one,two,Except.mapError,bind,Except.bind] at ok
        | ok e =>
          cases amount : filedAmounts hearing tariff h source file.terms d e with
          | error err => simp [start,one,two,amount,Except.mapError,bind,Except.bind] at ok
          | ok amounts =>
            obtain ⟨award,p,loss⟩ := amounts
            cases finish : file.atTime close with
            | error err => simp [start,one,two,amount,finish,Except.mapError,bind,Except.bind] at ok
            | ok closing =>
              simp only [start,one,two,amount,finish,Except.mapError,bind,Except.bind] at ok
              split at ok
              · contradiction
              · rename_i nonempty
                cases ok
                obtain ⟨wt,joint,matched⟩ := filed_sound hearing tariff h source file.terms d e incident valid records amount
                obtain ⟨hd,kd,od⟩ := account_checked opening first d one
                obtain ⟨he,ke,oe⟩ := account_checked opening second e two
                subst first; subst second
                let xs := [true,false].filter fun order => decide
                  (observation (post opening file.terms d e p loss order) d.debt.id e.debt.id =
                    observation closing d.debt.id e.debt.id)
                have ne : xs ≠ [] := by intro nil; change ¬ xs.isEmpty = true at nonempty; simp [nil,List.isEmpty] at nonempty
                obtain ⟨order,mem⟩ : ∃ o, o ∈ xs := by cases eq : xs with
                  | nil => exact False.elim (ne eq)
                  | cons o tail => exact ⟨o,.head _⟩
                have same := (orders_exact hearing tariff h source file _ _ close dated start finish one two amount order).mp ⟨xs,original,mem⟩
                have money (debt : DebtAccount K P) (eligible : eligibleDebt file.terms debt.debt = true) :
                    debt.debt.asset = .money h.file.market.currency := by
                  simp only [eligibleDebt,Bool.and_eq_true,beq_iff_eq] at eligible
                  exact eligible.1.2.trans matched.currency
                obtain ⟨b,c,hb,hc,bal⟩ := observed_total hearing.assessment h joint opening closing file.terms d e matched
                  ⟨⟨⟨hd,rfl,od⟩,valid.1⟩,_,money d matched.firstEligible⟩
                  ⟨⟨⟨he,rfl,oe⟩,valid.1⟩,_,money e matched.secondEligible⟩ order same
                exact ⟨ne,wt,opening,closing,p,loss,b,c,rfl,rfl,joint,hb,hc,bal⟩

section Examples
open CourtAwardHistory.Examples

private def file (amount : Nat) (penaltyFirst agreed : Bool) (trigger := true) : SecurityPayment.File String String :=
  let ref := hearing.ref
  let r : Rule String := {debt := "пеня",condition := "наступление"}
  let q := {r with debt := "убытки"}
  let t : Terms String String := {
    id := "фонд",giver := ref.debtor,holder := ref.creditor
    asset := .money hearing.currency,starts := ⟨0,0⟩,initial := amount
    priorityAgreed := agreed,rules := if penaltyFirst then [r,q] else [q,r]}
  let row (id : String) (day : Nat) (e : Event String String) : SecurityPayment.Entry String String :=
    ⟨t.id,id,⟨day,0⟩,e⟩
  let (d,e) := Debt.ofCompensation "пеня" "убытки" hearing.currency ref.debtor ref.creditor ⟨12,4⟩
  ⟨t,[row "взнос" 1 (.receipt ⟨ref.debtor,ref.creditor,t.asset,amount,.fund⟩),
    row "счёт санкции" 2 (.arises d),row "счёт убытков" 3 (.arises e),
    row "акт" 5 (.fact (if trigger then "наступление" else "осмотр"))]⟩

private def reviewed := afterDecision 12 16
private def hearingAtCut :=
  {hearing with assessment := {hearing.assessment with cut := reviewed.cut, knownThrough := reviewed.knownThrough}}

private def runExample (f : SecurityPayment.File String String) :=
  reconcile hearingAtCut terms reviewed.ledger (fun _ => some hearingAtCut.ref) f "пеня" "убытки" ⟨5,0⟩

example : runExample (file 14 true true) = .ok (12,[true]) ∧
    runExample (file 14 false true) = .ok (12,[false]) ∧
    runExample (file 16 true false) = .ok (12,[true,false]) ∧
    runExample (file 14 false false) = .error (.journal .allocation) ∧
    runExample (file 14 true true false) = .error .mismatch := by
  repeat' first | apply And.intro | rfl

example : ∃ closing b c, (file 14 false true).atTime ⟨5,0⟩ = .ok closing ∧
    closing.debts.lookup "пеня" = some b ∧ closing.debts.lookup "убытки" = some c ∧
    b.remaining + c.remaining = 2 := by
  have ok : runExample (file 14 false true) = .ok (12,[false]) := rfl
  have records : (OffsetDamagesConsistency.model String String).admissible (settlement hearingAtCut.assessment reviewed.ledger 0) := by
    exact ⟨rfl,rfl,rfl,rfl,rfl,rfl⟩
  obtain ⟨_,_,opening,closing,_,_,b,c,start,finish,_,hb,hc,total⟩ :=
    reconcile_sound hearingAtCut terms reviewed.ledger _ _ _ _ _ ⟨rfl,⟨100,rfl⟩,rfl⟩
      ⟨rfl,rfl⟩ records ok
  have held : ((file 14 false true).atTime hearingAtCut.assessment.cut).map
      (fun state => state.fund.held) = .ok 14 := rfl
  rw [start] at held
  change Except.ok (ε := SecurityPayment.Issue) opening.fund.held = .ok 14 at held
  rw [Except.ok.inj held] at total
  exact ⟨closing,b,c,finish,hb,hc,total⟩

end Examples
end Obligations.Audit.CourtFundJournal
