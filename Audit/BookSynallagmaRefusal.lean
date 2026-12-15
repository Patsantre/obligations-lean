import Audit.BookSynallagmaCombined
namespace Obligations.Audit.BookSynallagma
open PerformanceTerm ReciprocalPerformance
variable {P A : Type} (s : Exchange P A) (t : Terms) (j : Journal) (day : Nat)

/-- Reconstruction for matched units cancelled on both sides, without revival. -/
def compatibleCut (cancelled : Nat) :=
  delivered s j day + cancelled ≤ s.count * s.unitPrice ∧
  paid s j day + cancelled ≤ s.count * s.unitPrice

def consistentThrough (sent cancelled : Nat) :=
  ∀ k, sent ≤ k → k ≤ day → compatibleCut s j k cancelled

theorem last_iff (sent cancelled : Nat) (order : sent ≤ day) :
    consistentThrough s j day sent cancelled ↔ compatibleCut s j day cancelled := by
  refine ⟨fun h => h day order (Nat.le_refl _),?_⟩
  intro h k _ u
  have a := Nat.mul_le_mul_right s.unitPrice (BookClock.grows s j .provider u)
  have b := BookClock.grows s j .customer u
  exact ⟨Nat.le_trans (Nat.add_le_add_right a _) h.1,Nat.le_trans (Nat.add_le_add_right b _) h.2⟩

theorem room (cancelled : Nat) :
    compatibleCut s j day cancelled ↔
      cancelled ≤ min (remaining s j .customer day) (uncovered s j day) := by
  have ⟨a,b⟩ := bounded s j day
  simp only [remaining,uncovered,Exchange.total,Nat.mul_sub_right_distrib,compatibleCut]
  change _ ↔ cancelled ≤ min (s.count*s.unitPrice - paid s j day)
    (s.count*s.unitPrice - delivered s j day)
  omega

def checked (d : Declaration) (q : Nat) :=
  pass s t j day .provider q (some d) ∧
    ∀ k, d.measure = .refuse →
      exercised s t j .customer d.measure d.risk d.delivered d.qty day = .ok k →
      compatibleCut s j day k

theorem checked_iff (d : Declaration) (ex : t.relation = .exchange)
    (due : mature s t j day .customer) (normal : t.courtWithoutOwnPerformance .provider = false)
    (refusal : d.measure = .refuse) (k : Nat)
    (ok : exercised s t j .customer d.measure d.risk d.delivered d.qty day = .ok k) (q : Nat) :
    checked s t j day d q ↔ compatibleCut s j day k ∧ pass s t j day .provider q := by
  constructor
  · rintro ⟨p,h⟩
    have e := h _ refusal ok
    have b := Nat.le_trans ((room _ _ _ _).mp e) (Nat.min_le_right ..)
    exact ⟨e,(ordinary_defence _ _ _ _ d ex due normal k ok b q).mp p⟩
  rintro ⟨e,p⟩
  have b := Nat.le_trans ((room _ _ _ _).mp e) (Nat.min_le_right ..)
  refine ⟨(ordinary_defence _ _ _ _ d ex due normal k ok b q).mpr p,?_⟩
  intro n _ eq
  rw [ok] at eq
  cases eq
  exact e

end Obligations.Audit.BookSynallagma
