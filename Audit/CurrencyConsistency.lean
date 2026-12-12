import Obligations.CurrencyPayment
import Obligations.Consistency

namespace Obligations.Audit.CurrencyConsistency
open CurrencyClause CurrencyPayment Consistency

inductive Reading where
  | sarbash | plenum54

/-- На с. 75 указаны общий курс и возможность установить иной курс или дату.
Порядок замены недоказанного курса и косвенная котировка относятся
к отдельной судебной трактовке. -/
def evidenceFor (r : Reading) (e : Evidence) : Evidence :=
  match r with
  | .plenum54 => e
  | .sarbash => {
      official := fun u d => match e.official u d with
        | .centralBank rate => .centralBank rate
        | _ => .missing
      special := fun src u d => match e.special src u d with
        | .proven rate => .proven rate
        | _ => .undetermined }

def officialRate (r : Reading) : OfficialQuote → Option Rate
  | .centralBank rate => some rate
  | .unquotedWithCross a b => match r with
    | .sarbash => none
    | .plenum54 => some (a.cross b)
  | .missing => none

def applicable (r : Reading) (v : Valuation) (e : Evidence) (u : DebtUnit) (day : Nat) :=
  let d := v.date day
  let official := officialRate r (e.official u d)
  match v.source with
  | .official => official
  | .byLaw | .byAgreement => match e.special v.source u d with
    | .proven rate => some rate
    | .undetermined => none
    | .courtFoundInsufficient => match r with
      | .sarbash => none
      | .plenum54 => official

theorem rate_matches (r : Reading) (v : Valuation) (e : Evidence) (u : DebtUnit) (day : Nat) :
    v.rateOn (evidenceFor r e) u day = (applicable r v e u day).elim
      (.error .rateEvidenceMissing) Except.ok := by
  cases v with
  | mk src date rounding =>
    cases special : e.special src u (date day) <;> cases src <;> cases r <;>
      cases off : e.official u (date day) <;>
      simp [Valuation.rateOn,evidenceFor,applicable,officialRate,off,special,OfficialQuote.resolve]

structure History (P I : Type) where
  seller : P
  buyer : P
  item : I
  nominalPrice : Nat
  unit : DebtUnit
  valuation : Valuation
  evidence : Evidence
  balance : Balance

def contract (h : History P I) : Sale P I Price :=
  ⟨h.seller,h.buyer,h.item,⟨h.nominalPrice,.equivalent h.unit h.valuation⟩⟩

def rublesDue (h : History P I) (rate : Option Rate) : Except Issue Nat :=
  if h.balance.outstanding.numerator = 0 then .ok 0
  else match rate with
    | none => .error .rateEvidenceMissing
    | some value => h.balance.outstanding.quote value h.valuation.rounding

structure Outcome where
  rate : Option Rate
  rubles : Except Issue Nat

inductive Finding (P : Type) where
  | conversion (result : Except Issue Conversion)
  | demand (result : Except Issue (Option (Obligation P Amount)))

def model : Model (History P I) Reading Unit Unit (Finding P) (P × P × Outcome) where
  admissible a := a.knownThrough.before a.cut = false
  possible a o := o.1 = a.history.buyer ∧ o.2.1 = a.history.seller ∧
    o.2.2.rate = applicable a.reading a.history.valuation a.history.evidence a.history.unit a.cut.day ∧
    o.2.2.rubles = rublesDue a.history o.2.2.rate
  derives a _ _ f :=
    let h := a.history
    let e := evidenceFor a.reading h.evidence
    match f with
    | .conversion result => result = (PaymentRule.equivalent h.unit h.valuation).atPayment e a.cut.day
    | .demand result => result = claimOn (contract h) e h.balance a.cut.day
  satisfies o _ f := match f with
    | .conversion result => result.toOption.map (·.rate) = o.2.2.rate ∧
        ∀ c, result = .ok c → c.medium = .rubles
    | .demand result => result = o.2.2.rubles.map
        (Money.paymentDuty o.1 o.2.1 (Amount.mk .rubles))
  gap a _ := applicable a.reading a.history.valuation a.history.evidence a.history.unit a.cut.day = none

theorem currency_realizable : JointlyRealizable (model (P := P) (I := I)) := by
  intro a _
  let h := a.history
  let rate := applicable a.reading h.valuation h.evidence h.unit a.cut.day
  refine ⟨(h.buyer,h.seller,⟨rate,rublesDue h rate⟩),⟨rfl,rfl,rfl,rfl⟩,?_⟩
  intro _ _ f hf
  cases f with
  | conversion result =>
    subst result
    simp [model,PaymentRule.atPayment,rate_matches,rate,h]
    split <;> simp_all [Option.elim,bind,Except.bind,pure,Except.pure,Except.toOption]
  | demand result =>
    subst result
    change claimOn (contract h) _ h.balance a.cut.day = (rublesDue h rate).map _
    by_cases zero : h.balance.outstanding.numerator = 0
    · simp [claimOn,rublesDue,zero,Money.paymentDuty,Except.map,pure,Except.pure]
    · cases hr : applicable a.reading h.valuation h.evidence h.unit a.cut.day <;>
        simp [claimOn,contract,zero,Clause.rule,PaymentRule.atPayment,rate_matches,hr,
          rublesDue,rate,bind,Except.bind,pure,Except.pure,Except.map]

/-- Полученный рублёвый перевод с неустановленным курсом оставляет расчёт
открытым. В журнале сохраняется явная ошибка доказательств. -/
theorem posted_without_rate [DecidableEq B] (h : History P I) (r : Reading)
    (t : Transfer B L) (day cut : Nat) (credited : t.wire.performanceDay = some day)
    (visible : day ≤ cut) (positive : h.nominalPrice ≠ 0) (rubles : t.paid.medium = .rubles)
    (missing : applicable r h.valuation h.evidence h.unit day = none) :
    balanceAsOf (contract h) (evidenceFor r h.evidence) [t] cut = .error .rateEvidenceMissing := by
  have rate := rate_matches r h.valuation h.evidence h.unit day
  rw [missing] at rate
  change h.valuation.rateOn (evidenceFor r h.evidence) h.unit day = .error .rateEvidenceMissing at rate
  exact missingRateOnTransfer _ _ _ _ _ _ _ rfl positive credited visible rubles rate

theorem currency_compatible : Compatible (model (P := P) (I := I)) :=
  joint_implies_compatible _ currency_realizable

end Obligations.Audit.CurrencyConsistency
