/-! С. В. Сарбаш, «Элементарная догматика обязательств», 2016, § 1, с. 10–12.
Элементарная обязанность и соответствующее ей требование в модели с одним
должником и одним кредитором. -/

namespace Obligations

inductive Content (Act : Type) where
  | perform (act : Act)
  | refrain (act : Act)
  deriving DecidableEq

/-- Факт относится к конкретному действию, лицу и периоду из условия задачи. -/
def Content.Respected {Act : Type} (occurred : Act → Prop) : Content Act → Prop
  | .perform a => occurred a
  | .refrain a => ¬ occurred a

/-- Если в согласованный период магазин всё же открыт, условие о воздержании нарушено. -/
theorem openingDefeatsRestraint {Act : Type} (occurred : Act → Prop) (openShop : Act)
    (opened : occurred openShop) : ¬ Content.Respected occurred (.refrain openShop) := by
  intro respected
  exact respected opened

structure Obligation (Party Act : Type) where
  debtor : Party
  creditor : Party
  content : Content Act

/-- Кому, к кому и о чём принадлежит требование из данной обязанности.
Наступление срока исполнения здесь ещё не рассматривается. -/
def Obligation.MatchesClaim {Party Act : Type} (o : Obligation Party Act)
    (claimant respondent : Party) (requested : Content Act) : Prop :=
  claimant = o.creditor ∧ respondent = o.debtor ∧ requested = o.content

end Obligations
