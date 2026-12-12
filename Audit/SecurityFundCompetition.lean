import Audit.SecurityFundSequence
import Obligations.SecurityPaymentExamples

namespace Obligations.Audit.SecurityFundCompetition
open SecurityPayment SecurityFundSequence SecurityFundDischarge Consistency
variable [DecidableEq K] [DecidableEq P]

private theorem filter_lookup {V : Type} (rows : List (K × V)) (x y : K) (h : x ≠ y) :
    (rows.filter (fun r => r.1 != x)).lookup y = rows.lookup y := by
  induction rows with
  | nil => rfl
  | cons pair rows ih =>
    obtain ⟨k,v⟩ := pair
    by_cases first : k = x
    · subst k
      simp [List.filter,h,Ne.symm h,List.lookup,ih]
      split <;> simp_all
    · simp [List.filter,first,List.lookup,ih]
      split <;> simp_all [List.lookup]

theorem other_account (s : State K P) (t : Terms K P) (d : DebtAccount K P) (n : Nat)
    (other : K) (found : s.debts.lookup d.debt.id = some d) (different : d.debt.id ≠ other) :
    (s.applyCredit t d.debt.id n).debts.lookup other = s.debts.lookup other := by
  cases eligible : eligibleDebt t d.debt with
  | false => simp [State.applyCredit,found,eligible,Id.run]
  | true =>
    simp only [State.applyCredit,found,eligible,Id.run]
    change ((d.debt.id,_) :: s.debts.filter (fun r => r.1 != d.debt.id)).lookup other = _
    simp [List.lookup,different,Ne.symm different,filter_lookup _ _ _ different]
    split <;> simp_all

/-- Максимум, допустимый по требованию до учёта денег, оставшихся в фонде. -/
def demand (t : Terms K P) (d : DebtAccount K P) (cap : Nat) :=
  if eligibleDebt t d.debt then min cap d.remaining else 0

def shares (held first second : Nat) :=
  (min held first, min (held - min held first) second)

theorem shares_total (h a b : Nat) : (shares h a b).1 + (shares h a b).2 = min h (a+b) := by
  simp only [shares]
  omega

theorem order_independent (h a b : Nat) :
    ((shares h a b).1 = (shares h b a).2 ∧ (shares h a b).2 = (shares h b a).1) ↔
      h = 0 ∨ a = 0 ∨ b = 0 ∨ a+b ≤ h := by
  simp only [shares]
  omega

def ledger (s : State K P) (t : Terms K P) (d e : DebtAccount K P) (n m : Nat) :=
  (s.applyCredit t d.debt.id n).applyCredit t e.debt.id m

private theorem debit_eq (s : State K P) (t : Terms K P) (d : DebtAccount K P) (n : Nat) :
    (if eligibleDebt t d.debt then min s.fund.held (min n d.remaining) else 0) =
      min s.fund.held (demand t d n) := by
  cases eq : eligibleDebt t d.debt <;> simp [demand,eq]

theorem ledger_exact (s : State K P) (t : Terms K P) (d e : DebtAccount K P) (n m : Nat)
    (hd : s.debts.lookup d.debt.id = some d) (he : s.debts.lookup e.debt.id = some e)
    (distinct : d.debt.id ≠ e.debt.id)
    (od : d.inPosition ≤ d.directlyPaid + d.fromFund + d.dischargedOtherwise)
    (oe : e.inPosition ≤ e.directlyPaid + e.fromFund + e.dischargedOtherwise) :
    let r := ledger s t d e n m
    let x := shares s.fund.held (demand t d n) (demand t e m)
    ∃ a b, r.debts.lookup d.debt.id = some a ∧ r.debts.lookup e.debt.id = some b ∧
      a.remaining + x.1 = d.remaining ∧ b.remaining + x.2 = e.remaining ∧
      a.outstanding + x.1 = d.outstanding ∧ b.outstanding + x.2 = e.outstanding ∧
      r.fund.held + x.1 + x.2 = s.fund.held ∧ r.fund.used = s.fund.used + x.1 + x.2 := by
  let mid := s.applyCredit t d.debt.id n
  have other : mid.debts.lookup e.debt.id = some e :=
    (other_account s t d n _ hd distinct).trans he
  obtain ⟨a,ha,da,fa,hold₁,use₁,_⟩ := creditBalances s t _ n d hd rfl od
  obtain ⟨b,hb,db,fb,hold₂,use₂,_⟩ := creditBalances mid t _ m e other rfl oe
  rw [debit_eq] at da fa hold₁ use₁ db fb hold₂ use₂
  have balance : mid.fund.held = s.fund.held - min s.fund.held (demand t d n) := by
    change mid.fund.held + _ = _ at hold₁
    omega
  rw [balance] at db fb hold₂ use₂
  refine ⟨a,b,(other_account mid t e m _ other distinct.symm).trans ha,hb,da,db,fa,fb,?_,?_⟩
  all_goals dsimp only [shares,ledger]; dsimp only [mid] at *; omega

def assessment (s : State K P) (t : Terms K P) (d : DebtAccount K P) (n : Nat)
    (cut known : Surety.Moment) : SecurityFundSequence.File K P :=
  ⟨⟨s,t,d.debt.id,d,n⟩,cut,known,()⟩

/-- На второй шаг переносится фактическое состояние после первого.
Для обеих проводок расчёт исполнения и ведомость обеспечения дают один исход. -/
theorem joint_postings (s : State K P) (t : Terms K P) (d e : DebtAccount K P)
    (n m : Nat) (cut known : Surety.Moment) (distinct : d.debt.id ≠ e.debt.id)
    (first : dischargeModel.admissible (assessment s t d n cut known))
    (second : dischargeModel.admissible (assessment s t e m cut known)) :
    let mid := s.applyCredit t d.debt.id n
    ∃ x y, Composition.Witness dischargeModel (assessment s t d n cut known) (mid,x) ∧
      Composition.Witness dischargeModel (assessment mid t e m cut known) (ledger s t d e n m,y) := by
  let mid := s.applyCredit t d.debt.id n
  have found := other_account s t d n e.debt.id first.1.1.1 distinct
  have moved : dischargeModel.admissible (assessment mid t e m cut known) :=
    ⟨⟨⟨found.trans second.1.1.1,second.1.1.2⟩,second.1.2⟩,second.2⟩
  obtain ⟨⟨left,x⟩,wx⟩ := jointly_realizable _ first
  obtain ⟨⟨right,y⟩,wy⟩ := jointly_realizable _ moved
  have hx : left = mid := (wx.2 (.inl ()) (.inl ()) (.inl (.posted _)) rfl).symm
  have hy : right = ledger s t d e n m := (wy.2 (.inl ()) (.inl ()) (.inl (.posted _)) rfl).symm
  subst left
  subst right
  exact ⟨x,y,wx,wy⟩

/-- Фактические записи журнала в обоих порядках. Совпадение созревших
остатков проверяется для каждого идентификатора отдельно. -/
theorem balances_agree_iff (s : State K P) (t : Terms K P) (d e : DebtAccount K P) (n m : Nat)
    (hd : s.debts.lookup d.debt.id = some d) (he : s.debts.lookup e.debt.id = some e)
    (distinct : d.debt.id ≠ e.debt.id)
    (od : d.inPosition ≤ d.directlyPaid + d.fromFund + d.dischargedOtherwise)
    (oe : e.inPosition ≤ e.directlyPaid + e.fromFund + e.dischargedOtherwise) :
    let l := ledger s t d e n m
    let r := ledger s t e d m n
    (∀ k ∈ [d.debt.id,e.debt.id], (l.debts.lookup k).map DebtAccount.remaining =
      (r.debts.lookup k).map DebtAccount.remaining) ↔
      s.fund.held = 0 ∨ demand t d n = 0 ∨ demand t e m = 0 ∨
        demand t d n + demand t e m ≤ s.fund.held := by
  obtain ⟨a,b,ha,hb,da,db,_⟩ := ledger_exact s t d e n m hd he distinct od oe
  obtain ⟨c,f,hc,hf,ec,ef,_⟩ := ledger_exact s t e d m n he hd distinct.symm oe od
  dsimp only
  rw [← order_independent]
  constructor
  · intro obs
    have first := obs d.debt.id (.head _)
    have second := obs e.debt.id (.tail _ (.head _))
    simp [ha,hf] at first
    simp [hb,hc] at second
    exact ⟨by omega,by omega⟩
  · rintro ⟨first,second⟩ k mem
    simp [List.mem_cons] at mem
    rcases mem with rfl | rfl
    · simp [ha,hf]; omega
    · simp [hb,hc]; omega

/-- Общий эпизод неустойки и убытков из примера проекта. Здесь меняется
только договорная очередность. Следующий прямой платёж относится к убыткам. -/
private def episode (agreed reverseOrder : Bool) (day : Nat) :=
  let f := SecurityPaymentExamples.competing agreed
  let rules := if reverseOrder then f.terms.rules.reverse else f.terms.rules
  let history := {f with terms := {f.terms with rules}}
  (history.atTime ⟨day,18⟩).map fun s =>
    ((s.debts.lookup "пеня").map DebtAccount.remaining,
     (s.debts.lookup "ущерб").map (fun d => (d.remaining,d.excessDirect)),s.fund.used)

example : episode false true 4 = .error .allocation ∧
    episode true false 4 = .ok (some 0,some (10000,0),25000) ∧
    episode true true 4 = .ok (some 10000,some (0,0),25000) ∧
    episode true false 5 = .ok (some 0,some (0,5000),25000) ∧
    episode true true 5 = .ok (some 10000,some (0,15000),25000) := by
  repeat' first | apply And.intro | rfl

end Obligations.Audit.SecurityFundCompetition
