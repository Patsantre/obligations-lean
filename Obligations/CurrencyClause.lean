import Obligations.Sale

/-! Сарбаш, гл. 2, § 11, с. 74–76. Статья 317 ГК РФ и пп. 27, 29–31
постановления Пленума ВС РФ № 54. Денежные суммы измеряются в выбранных
младших единицах. Для рубля это копейка. -/

namespace Obligations.CurrencyClause

inductive DebtUnit where
  | foreignCurrency (name : String)
  | conventional (name : String)
  deriving DecidableEq, Repr

inductive Medium where
  | rubles
  | foreignCurrency (name : String)
  deriving DecidableEq, Repr

/-- Отношение сумм в младших единицах: столько единиц валюты платежа
приходится на указанное количество единиц долга. Оба числа положительны. -/
structure Rate where
  paymentUnits : Nat
  debtUnits : Nat
  positivePayment : 0 < paymentUnits
  positiveDebt : 0 < debtUnits
  deriving DecidableEq, Repr

def Rate.one : Rate := ⟨1, 1, by decide, by decide⟩

/-- Обе котировки используют одну и ту же промежуточную единицу.
Сначала переходим к ней, затем от неё к копейке. -/
def Rate.cross (toIntermediate toRubles : Rate) : Rate :=
  ⟨toIntermediate.paymentUnits * toRubles.paymentUnits,
    toIntermediate.debtUnits * toRubles.debtUnits,
    Nat.mul_pos toIntermediate.positivePayment toRubles.positivePayment,
    Nat.mul_pos toIntermediate.positiveDebt toRubles.positiveDebt⟩

inductive Rounding where
  | exact
  | agreedHalfUp
  deriving DecidableEq

inductive Issue where
  | foreignClauseUndetermined
  | contractCannotBeAssumed
  | rateEvidenceMissing
  | paymentRoundingNeeded
  | wrongMedium
  | installmentMismatch
  | outOfOrder
  deriving DecidableEq, Repr

/-- Округление половины вверх применяется лишь при таком условии расчёта.
Без установленного правила дробная копейка требует уточнения. -/
def Rate.quote (r : Rate) (units : Nat) (rounding : Rounding) : Except Issue Nat :=
  let n := units * r.paymentUnits
  match rounding with
  | .exact =>
    if n % r.debtUnits = 0 then .ok (n / r.debtUnits) else .error .paymentRoundingNeeded
  | .agreedHalfUp => .ok ((2 * n + r.debtUnits) / (2 * r.debtUnits))

/-- Расчётный остаток в единицах долга. После обратного пересчёта
рублёвого платежа он может содержать долю евроцента. -/
structure Nominal where
  numerator : Nat
  denominator : Nat
  positive : 0 < denominator
  deriving DecidableEq, Repr

def Nominal.whole (units : Nat) : Nominal := ⟨units, 1, by decide⟩
instance (n : Nat) : OfNat Nominal n := ⟨.whole n⟩

def Nominal.reduced (n d : Nat) (pos : 0 < d) : Nominal :=
  let factor := Nat.gcd n d
  ⟨n / factor, d / factor, by
    apply (Nat.le_div_iff_mul_le (Nat.gcd_pos_of_pos_right n pos)).2
    simpa using (Nat.gcd_le_right (m := n) d pos)⟩

theorem Nominal.reducedValue (n d : Nat) (pos : 0 < d) :
    (reduced n d pos).numerator * d = n * (reduced n d pos).denominator := by
  change n / n.gcd d * d = n * (d / n.gcd d)
  calc
    _ = n / n.gcd d * (n.gcd d * (d / n.gcd d)) := by
      rw [Nat.mul_comm (n.gcd d), Nat.div_mul_cancel (Nat.gcd_dvd_right n d)]
    _ = _ := by rw [← Nat.mul_assoc, Nat.div_mul_cancel (Nat.gcd_dvd_left n d)]

def Nominal.quote (n : Nominal) (r : Rate) (rounding : Rounding) : Except Issue Nat :=
  let scaled : Rate := ⟨r.paymentUnits, r.debtUnits * n.denominator, r.positivePayment,
    Nat.mul_pos r.positiveDebt n.positive⟩
  scaled.quote n.numerator rounding

/-- Вычитание уже погашенной части (верхнюю границу проверяет вызывающий код). -/
def Nominal.subtract (a b : Nominal) : Nominal :=
  .reduced (a.numerator * b.denominator - b.numerator * a.denominator)
    (a.denominator * b.denominator) (Nat.mul_pos a.positive b.positive)

inductive Source where
  | official | byLaw | byAgreement
  deriving DecidableEq

structure Valuation where
  source : Source := .official
  /-- По умолчанию — день платежа. Здесь можно задать применимую дату
  по закону или договору (например, установленный день отгрузки). -/
  date : Nat → Nat := id
  rounding : Rounding := .exact

inductive OfficialQuote where
  | centralBank (rate : Rate)
  | unquotedWithCross (toIntermediate intermediateToRubles : Rate)
  | missing

inductive SpecialQuote where
  | proven (rate : Rate)
  | courtFoundInsufficient
  | undetermined

/-- Для кросс-курса установлены отсутствие прямой котировки Банка России,
надлежащий источник и доказательства обеих котировок на нужную дату. -/
structure Evidence where
  official : DebtUnit → Nat → OfficialQuote
  special : Source → DebtUnit → Nat → SpecialQuote

def OfficialQuote.resolve : OfficialQuote → Except Issue Rate
  | .centralBank r => .ok r
  | .unquotedWithCross a b => .ok (a.cross b)
  | .missing => .error .rateEvidenceMissing

def Valuation.rateOn (v : Valuation) (e : Evidence) (unit : DebtUnit)
    (paymentDay : Nat) : Except Issue Rate :=
  let day := v.date paymentDay
  match v.source with
  | .official => (e.official unit day).resolve
  | .byLaw | .byAgreement =>
    match e.special v.source unit day with
    | .proven r => .ok r
    | .courtFoundInsufficient => (e.official unit day).resolve
    | .undetermined => .error .rateEvidenceMissing

inductive ForeignClauseStatus where
  | permittedByLaw
  | invalidButContractSurvivesUnperformed
  | contractDoesNotSurvive
  | undetermined

inductive Clause where
  | rubles
  | equivalent (unit : DebtUnit) (valuation : Valuation)
  | foreignDebtPaymentUnspecified (currency : String) (valuation : Valuation)
  | foreignPayment (currency : String) (status : ForeignClauseStatus) (ifRubleEquivalent : Valuation)

structure Price where
  amount : Nat
  terms : Clause

structure Conversion where
  medium : Medium
  rate : Rate
  rounding : Rounding

inductive PaymentRule where
  | nominal (medium : Medium)
  | equivalent (unit : DebtUnit) (valuation : Valuation)

def Clause.rule : Clause → Except Issue PaymentRule
  | .rubles => .ok (.nominal .rubles)
  | .equivalent unit v => .ok (.equivalent unit v)
  | .foreignDebtPaymentUnspecified code v
  | .foreignPayment code .invalidButContractSurvivesUnperformed v =>
    .ok (.equivalent (.foreignCurrency code) v)
  | .foreignPayment code .permittedByLaw _ => .ok (.nominal (.foreignCurrency code))
  | .foreignPayment _ .contractDoesNotSurvive _ => .error .contractCannotBeAssumed
  | .foreignPayment _ .undetermined _ => .error .foreignClauseUndetermined

def PaymentRule.medium : PaymentRule → Medium
  | .nominal m => m
  | .equivalent .. => .rubles

def PaymentRule.atPayment (rule : PaymentRule) (e : Evidence) (day : Nat) :
    Except Issue Conversion := do
  match rule with
  | .nominal m => return ⟨m, .one, .exact⟩
  | .equivalent unit v => return ⟨.rubles, ← v.rateOn e unit day, v.rounding⟩

end Obligations.CurrencyClause
