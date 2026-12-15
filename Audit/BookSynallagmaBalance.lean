import Audit.BookSynallagmaSuits
namespace Obligations.Audit.BookSynallagma
open PerformanceTerm ReciprocalPerformance
variable {P A : Type} (s : Exchange P A) (t : Terms) (j : Journal) (day : Nat)

variable (ex : t.relation = .exchange) (due : ∀ i, mature s t j day i)
    (normal : ∀ i, t.courtWithoutOwnPerformance i = false)


theorem exclusive (p q : Nat) :
    ¬ (pass s t j day .provider p ∧ pass s t j day .customer q) := by
  rw [provider _ _ _ _ _ ex (due _) (normal _),customer _ _ _ _ _ ex (due _) (normal _)]
  rintro ⟨⟨a,b⟩,⟨_,d⟩⟩
  exact Nat.not_lt_of_ge (Nat.le_trans (Nat.le_add_right _ _) d) (Nat.lt_of_lt_of_le (Nat.lt_add_of_pos_right a) b)

theorem limits (p q : Nat) :
    (pass s t j day .provider p ↔ 0 < p ∧ p ≤ delivered s j day - paid s j day) ∧
    (pass s t j day .customer q ↔ 0 < q ∧ q ≤ (paid s j day - delivered s j day) / s.unitPrice) := by
  rw [provider _ _ _ _ _ ex (due _) (normal _),customer _ _ _ _ _ ex (due _) (normal _)]
  rw [Nat.le_div_iff_mul_le s.positivePrice]
  by_cases pos : 0 < q
  · have := Nat.mul_pos pos s.positivePrice
    omega
  omega

theorem neither :
    (∀ i q, ¬ pass s t j day i q) ↔
      delivered s j day ≤ paid s j day ∧ paid s j day < delivered s j day + s.unitPrice := by
  constructor
  · intro no
    have p := no .provider 1
    have q := no .customer 1
    rw [provider _ _ _ _ _ ex (due _) (normal _)] at p
    rw [customer _ _ _ _ _ ex (due _) (normal _),Nat.one_mul] at q
    omega
  intro h i q
  cases i with
  | provider => rw [provider _ _ _ _ _ ex (due _) (normal _)]; omega
  | customer =>
    rw [customer _ _ _ _ _ ex (due _) (normal _)]
    rintro ⟨pos,e⟩
    have bound := Nat.mul_le_mul_right s.unitPrice pos
    rw [Nat.one_mul] at bound
    omega

end Obligations.Audit.BookSynallagma
