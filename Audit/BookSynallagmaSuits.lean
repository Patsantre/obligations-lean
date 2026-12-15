import Audit.BookTriggerTests
namespace Obligations.Audit.BookSynallagma
open PerformanceTerm ReciprocalPerformance
variable {P A : Type} (s : Exchange P A) (t : Terms) (j : Journal) (day : Nat)

def mature (side : Side) := ∃ w, (t.deadline side).period s j side t.calendar day =
  .ok (.determined w) ∧ w.last ≤ day

def pass (side : Side) (q : Nat) (d : Option Declaration := none) :=
  suit s t j side q day d {} = .ok (.passes328 (s.obligation side.other q))

def effect (side : Side) : Option Declaration → Except Issue Nat
  | none => .ok 0
  | some d => exercised s t j side.other d.measure d.risk d.delivered d.qty day

theorem suit_iff (side : Side) (q : Nat) (d : Option Declaration)
    (ex : t.relation = .exchange) (due : mature s t j day side.other) :
    pass s t j day side q d ↔ 0 < q ∧ ∃ shield, effect s t j day side d = .ok shield ∧
      q + shield ≤ remaining s j side.other day ∧
      (t.courtWithoutOwnPerformance side = true ∨
       s.value side.other (supplied s j side.other day + q) ≤ s.value side (supplied s j side day)) := by
  let a : Consistency.Assessment (ReciprocalConsistency.History P A) Unit :=
    ⟨⟨s,t,j,side,d⟩,⟨day,0⟩,⟨day,0⟩,()⟩
  have ok : ReciprocalConsistency.model.admissible a :=
    ⟨by simp [a,Surety.Moment.before],ex,due⟩
  obtain ⟨out,h,w⟩ := ReciprocalConsistency.reciprocal_realizable a ok
  have eq : pass s t j day side q d ↔ out q := by
    constructor
    · intro p
      exact (w () q true (iff_of_true rfl p)).mp rfl
    intro g
    apply Classical.byContradiction
    intro p
    exact Bool.noConfusion ((w () q false (iff_of_false (by decide) p)).mpr g)
  rw [eq]
  cases d <;> exact h q

def delivered := supplied s j .provider day * s.unitPrice
def paid := supplied s j .customer day

theorem bounded :
    delivered s j day ≤ s.count * s.unitPrice ∧ paid s j day ≤ s.count * s.unitPrice :=
  ⟨Nat.mul_le_mul_right _ (Nat.min_le_left ..),Nat.min_le_left ..⟩

theorem provider (q : Nat) (ex : t.relation = .exchange) (due : mature s t j day .customer)
    (normal : t.courtWithoutOwnPerformance .provider = false) :
    pass s t j day .provider q ↔ 0 < q ∧ paid s j day + q ≤ delivered s j day := by
  rw [suit_iff _ _ _ _ .provider q none ex due]
  simp [effect,Side.other,normal,Exchange.value,remaining,Exchange.total,paid,delivered]
  have h := (bounded s j day).1
  unfold delivered at h
  omega

theorem customer (q : Nat) (ex : t.relation = .exchange) (due : mature s t j day .provider)
    (normal : t.courtWithoutOwnPerformance .customer = false) :
    pass s t j day .customer q ↔ 0 < q ∧ delivered s j day + q * s.unitPrice ≤ paid s j day := by
  rw [suit_iff _ _ _ _ .customer q none ex due]
  simp [effect,Side.other,normal,Exchange.value,remaining,Exchange.total,paid,delivered,Nat.add_mul]
  have h := (bounded s j day).2
  unfold paid at h
  intro _ e
  have l : (supplied s j .provider day + q) * s.unitPrice ≤ s.count * s.unitPrice := by
    rw [Nat.add_mul]
    exact Nat.le_trans e h
  have u : supplied s j .provider day + q ≤ s.count := by
    rw [Nat.mul_comm _ s.unitPrice,Nat.mul_comm s.count] at l
    exact Nat.le_of_mul_le_mul_left l s.positivePrice
  omega

end Obligations.Audit.BookSynallagma
