import Audit.BookLossShareRemainder
namespace Obligations.Audit.BookLossShare
open PluralObligation Recourse
open BookMatrix (drop fill erase plus minus fill_spec single point le_total)
variable {n face : Nat}

variable (d : Division n face) (f : Fin n) (loss : Nat)

def burden (b : Fin n → Nat) (i : Fin n) :=
  (if i = f then d.amount f - loss else d.amount i) + extra f loss b i

theorem failed_cost (b : Fin n → Nat) (h : bonus f loss b) :
    burden d f loss b f = d.amount f - loss := by
  have v := h.1 f
  simp [spread,drop] at v
  simp [burden,extra,spread,drop,v]

theorem conserved (within : loss ≤ d.amount f) (b : Fin n → Nat) (h : bonus f loss b) :
    sumMembers n (burden d f loss b) = face := by
  have e := RecourseAllocation.replaced_sum f d.amount (d.amount f - loss)
  rw [d.covers] at e
  unfold burden
  rw [plus,extra_total f loss b h]
  omega

theorem exact_at (i : Fin n) (other : i ≠ f) (k : Nat) :
    (∃ b, bonus f loss b ∧ burden d f loss b i = k) ↔
      let lo := d.amount i + loss / (n-1)
      k = lo ∨ (loss % (n-1) ≠ 0 ∧ k = lo + 1) := by
  dsimp only
  constructor
  · rintro ⟨b,h,rfl⟩
    have := (bonus_at f loss i other (b i)).mp ⟨b,h,rfl⟩
    simp [burden,extra,spread,drop,other]
    omega
  rintro (rfl|⟨r,rfl⟩)
  · obtain ⟨b,h,v⟩ := (bonus_at f loss i other 0).mpr ⟨by decide,Nat.zero_le _⟩
    exact ⟨b,h,by simp [burden,extra,spread,drop,other,v]⟩
  obtain ⟨b,h,v⟩ := (bonus_at f loss i other 1).mpr ⟨by decide,by omega⟩
  exact ⟨b,h,by simp [burden,extra,spread,drop,other,v,Nat.add_assoc]⟩

theorem unique_iff (payer : Fin n) (diff : payer ≠ f) :
    (∀ b c, bonus f loss b → bonus f loss c → burden d f loss b = burden d f loss c) ↔
      loss % (n-1) = 0 := by
  constructor
  · intro h
    apply Classical.byContradiction
    intro rem
    let lo := d.amount payer + loss / (n-1)
    obtain ⟨b,u,x⟩ := (exact_at d f loss payer diff lo).mpr (Or.inl rfl)
    obtain ⟨c,v,y⟩ := (exact_at d f loss payer diff (lo+1)).mpr (Or.inr ⟨rem,rfl⟩)
    rw [h b c u v,y] at x
    omega
  intro r b c hb hc
  funext i
  have x := le_total b i
  have y := le_total c i
  rw [hb.2,r] at x
  rw [hc.2,r] at y
  simp [burden,extra,Nat.eq_zero_of_le_zero x,Nat.eq_zero_of_le_zero y]

theorem gross_agrees (payer : Fin n) (ne : f ≠ payer) (within : loss ≤ d.amount f)
    (divides : loss % (n-1) = 0) (b : Fin n → Nat) (h : bonus f loss b) (i : Fin n) :
    (Recovery.loss f ne loss within : Recovery d payer).gross i =
      some (if i = payer ∨ i = f then 0 else burden d f loss b i) := by
  have x := le_total b i
  rw [h.2,divides] at x
  by_cases hp : i = payer
  · simp [Recovery.gross,hp]
  by_cases hf : i = f <;>
    simp [Recovery.gross,hp,hf,ne,divides,burden,extra,spread,drop,Nat.eq_zero_of_le_zero x]

end Obligations.Audit.BookLossShare
