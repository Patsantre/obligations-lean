import Audit.BookSynallagmaForecast
namespace Obligations.Audit.BookSynallagma
open PerformanceTerm ReciprocalPerformance
variable {P A : Type} (s : Exchange P A) (t : Terms) (j : Journal) (day : Nat)

theorem partition_iff (m : Measure) (ex : t.relation = .exchange)
    (delay : late s t j day .provider) (pro : t.scope .customer m = .proportional)
    (due : mature s t j day .customer) (normal : t.courtWithoutOwnPerformance .provider = false)
    (p : Protection) (ok : protection s t j .customer m none day = .ok p) (q : Nat) :
    pass s t j day .provider q ↔ 0 < q ∧ q + p.qty ≤ remaining s j .customer day := by
  rw [shield _ _ _ _ _ ex delay pro] at ok
  cases ok
  rw [provider _ _ _ _ _ ex due normal]
  simp only
  have bal := partition s j day
  unfold delivered paid at *
  omega

theorem declaration (d : Declaration) (ex : t.relation = .exchange)
    (due : mature s t j day .customer) (normal : t.courtWithoutOwnPerformance .provider = false)
    (n : Nat) (ok : exercised s t j .customer d.measure d.risk d.delivered d.qty day = .ok n)
    (q : Nat) :
    pass s t j day .provider q (some d) ↔
      0 < q ∧ q ≤ min (remaining s j .customer day - n) (delivered s j day - paid s j day) := by
  rw [suit_iff _ _ _ _ .provider q (some d) ex due]
  simp [effect,Side.other,ok,normal,Exchange.value,delivered,paid]
  omega

theorem ordinary_defence (d : Declaration) (ex : t.relation = .exchange)
    (due : mature s t j day .customer) (normal : t.courtWithoutOwnPerformance .provider = false)
    (n : Nat) (ok : exercised s t j .customer d.measure d.risk d.delivered d.qty day = .ok n)
    (bound : n ≤ uncovered s j day) (q : Nat) :
    pass s t j day .provider q (some d) ↔ pass s t j day .provider q := by
  rw [declaration _ _ _ _ _ ex due normal n ok,provider _ _ _ _ _ ex due normal]
  have bal := partition s j day
  unfold delivered paid at *
  omega

end Obligations.Audit.BookSynallagma
