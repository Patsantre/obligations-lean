import Audit.BookPartiesRights
namespace Obligations.Audit.BookParties

/- С. 24. Возможные носители права различаются в версиях фактов.
Для простого обязательства в каждой версии имеется один кредитор. -/
variable {P A : Type} (debtor : P) (act : Content A) (candidates : P → Prop)

def disputed := ∃ x y, candidates x ∧ candidates y ∧ x ≠ y

def version (c : P) (ne : debtor ≠ c) : Relation P A Unit :=
  ⟨fun _ => ⟨debtor,c,act⟩,(),fun _ => ne,fun _ => False,fun _ _ _ => False⟩

theorem version_exact (c : P) (ne : debtor ≠ c) (q : Query P A) :
    right (version debtor act c ne) q ↔
      q.claimant = c ∧ q.respondent = debtor ∧ q.content = act := by
  simp [right,entitled,version]

def certain (p : P) := ∀ c, candidates c → ∀ h : debtor ≠ c,
  right (version debtor act c h) ⟨p,debtor,act⟩

theorem known_exact (separate : ∀ c, candidates c → debtor ≠ c) (p : P) :
    certain debtor act candidates p ↔ ∀ c, candidates c → p = c := by
  constructor
  · intro h c hc
    exact ((version_exact _ _ _ _ _).mp (h c hc (separate c hc))).1
  intro h c hc ne
  exact (version_exact _ _ _ _ _).mpr ⟨h c hc,rfl,rfl⟩

theorem ambiguity_exact (existsParty : ∃ c, candidates c)
    (separate : ∀ c, candidates c → debtor ≠ c) :
    disputed candidates ↔ ¬ ∃ p, certain debtor act candidates p := by
  constructor
  · rintro ⟨x,y,hx,hy,ne⟩ ⟨p,k⟩
    have e := (known_exact _ _ _ separate p).mp k
    exact ne ((e x hx).symm.trans (e y hy))
  intro no
  obtain ⟨x,hx⟩ := existsParty
  apply Classical.byContradiction
  intro unique
  exact no ⟨x,(known_exact _ _ _ separate x).mpr fun c hc =>
    Classical.byContradiction fun ne => unique ⟨x,c,hx,hc,ne⟩⟩

def deposit (blocked obvious : Bool) :=
  Deposit.route .book2016 .money .notary (.legal {
    cannotPerformBecauseOfFactsBelow := blocked
    obviouslyUncertainCreditor := obvious })

theorem dispute_deposit (existsParty : ∃ c, candidates c)
    (separate : ∀ c, candidates c → debtor ≠ c) (blocked obvious : Bool)
    (evidence : obvious = true ↔ disputed candidates) :
    deposit blocked obvious = .ordinaryDeposit ↔
      blocked = true ∧ ¬ ∃ p, certain debtor act candidates p := by
  rw [← ambiguity_exact _ _ _ existsParty separate,← evidence]
  cases blocked <;> cases obvious <;> decide

end Obligations.Audit.BookParties
