import Audit.BookPartiesGroup
namespace Obligations.Audit.BookParties

variable {P A : Type}

/-- Третье лицо по отношению к сторонам исходной связи.
Лишь адресат права и основание. Конкуренция получателей отдельно. -/
structure Payout (P A : Type) where
  recipient : P
  benefit : A

def insurance (company employer employee : P) (ne : company ≠ employer) (pay : A)
    (basis : Basis) : Relation P (Payout P A) Unit :=
  ⟨fun _ => ⟨company,employer,.perform ⟨employee,pay⟩⟩,(),fun _ => ne,
    (· = employee),fun b p _ => b = basis ∧ p = employee⟩

theorem beneficiary (company employer employee : P) (ne : company ≠ employer)
    (other : company ≠ employee) (diff : employer ≠ employee) (pay : A) (basis : Basis) :
    let r := insurance company employer employee ne pay basis
    ¬ party r employee ∧ right r ⟨employee,company,.perform ⟨employee,pay⟩⟩ ∧
      ∀ p x, ¬ right r ⟨p,employee,x⟩ := by
  intro r
  have third : ¬ party r employee := by simp [r,party,insurance,other,diff]
  exact ⟨third,⟨(),.inr ⟨third,basis,rfl,rfl⟩,rfl,rfl⟩,fun p x => third_never_owes _ _ third⟩

theorem one_recipient (company employer employee : P) (ne : company ≠ employer)
    (pay : A) (basis : Basis) (who toPerson : P) (benefit : A)
    (h : right (insurance company employer employee ne pay basis)
      ⟨who,company,.perform ⟨toPerson,benefit⟩⟩) :
    toPerson = employee ∧ benefit = pay := by
  obtain ⟨_,_,_,e⟩ := h
  exact Payout.mk.inj (Content.perform.inj e)

theorem both_sides (a b p : P) (ne : a ≠ b) (other : a ≠ p) (diff : b ≠ p)
    (x y : Content A) (b₁ b₂ : Basis) :
    let r := {bilateral a b ne x y with grant := fun basis who side =>
      who = p ∧ basis = (if side = .provider then b₁ else b₂)}
    right r ⟨p,a,x⟩ ∧ right r ⟨p,b,y⟩ ∧ ∀ creditor c, ¬ right r ⟨creditor,p,c⟩ := by
  intro r
  have third : ¬ party r p := by
    rintro ⟨i,h⟩
    cases i <;> simp [r,bilateral,other,diff] at h
  exact ⟨⟨.provider,.inr ⟨third,b₁,rfl,rfl⟩,rfl,rfl⟩,
    ⟨.customer,.inr ⟨third,b₂,rfl,rfl⟩,rfl,rfl⟩,fun c x => third_never_owes _ _ third⟩

def promise (d c named : P) (ne : d ≠ c) (obtainBond : P → A) : Relation P A Unit :=
  ⟨fun _ => SeveralDebtors.promiseOfSurety d c named obtainBond,(),fun _ => ne,
    (· = named),fun _ _ _ => False⟩

theorem named_surety (d c named : P) (ne : d ≠ c) (out : named ≠ d) (obtainBond : P → A) :
    let r := promise d c named ne obtainBond
    right r ⟨c,d,.perform (obtainBond named)⟩ ∧
      ∀ p x, ¬ right r ⟨p,named,x⟩ := by
  intro r
  refine ⟨⟨(),.inl rfl,rfl,rfl⟩,?_⟩
  rintro p x ⟨_,_,e,_⟩
  exact out e

end Obligations.Audit.BookParties
