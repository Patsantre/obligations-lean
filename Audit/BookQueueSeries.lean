import Audit.BookQueueSanctions
namespace Obligations.Audit.BookQueue
open PaymentComponents CourtInterestSettlement

theorem split (s r : AmountsDue) (a b : Nat) :
    residual s (a+b) r ↔ ∃ m, residual s a m ∧ residual m b r := by
  constructor
  · intro h
    let paid : AmountsDue := ⟨s.interest-r.interest,s.penalty-r.penalty,s.damages-r.damages⟩
    obtain ⟨u,v⟩ := exists_balance paid a
    refine ⟨⟨r.interest+u.interest,r.penalty+u.penalty,r.damages+u.damages⟩,?_⟩
    simp only [residual,AmountsDue.total,paid] at h v ⊢
    omega
  rintro ⟨m,h,g⟩
  simp only [residual] at h g ⊢
  omega

structure Opening where
  ordinary : Debt
  separate : ordinary.delayInterest = 0
  sanctions : AmountsDue

structure Report where
  ordinary : Debt
  sanctions : AmountsDue
  excess : Nat

def Opening.total (d : Opening) := d.ordinary.total + d.sanctions.total

def posts (d : Opening) (o : Priority) (paid : Nat) (r : Report) :=
  let step := d.ordinary.settle paid o
  r.ordinary = step.remaining ∧ residual d.sanctions step.unapplied r.sanctions ∧
  r.excess = paid - d.total

theorem realizable (d : Opening) (o : Priority) (paid : Nat) :
    ∃ r, posts d o paid r := by
  obtain ⟨s,h⟩ := exists_balance d.sanctions (d.ordinary.settle paid o).unapplied
  exact ⟨⟨_,s,_⟩,rfl,h,rfl⟩

theorem accounting (d : Opening) (o : Priority) (paid : Nat) (r : Report)
    (h : posts d o paid r) :
    r.ordinary.delayInterest = 0 ∧
    r.ordinary.total + r.sanctions.total + paid = d.total + r.excess ∧
    (r.ordinary.total > 0 → r.sanctions = d.sanctions) := by
  obtain ⟨eq,rest,over⟩ := h
  have bal := settlementConserves d.ordinary paid o
  obtain ⟨delay,surplus⟩ := lastInLine d.ordinary paid o
  rw [← eq] at bal delay
  rw [d.separate,Nat.zero_sub] at delay
  simp only [Opening.total] at over ⊢
  have amount := rest.2.2.2
  refine ⟨delay,by omega,?_⟩
  intro positive
  have z : (d.ordinary.settle paid o).unapplied = 0 := by omega
  rw [z] at rest
  have one := (fixed_iff d.sanctions 0).mpr (.inl rfl)
  obtain ⟨s,_,unique⟩ := one
  exact (unique _ rest).trans (unique d.sanctions ⟨Nat.le_refl _,Nat.le_refl _,Nat.le_refl _,rfl⟩).symm

theorem determinate (d : Opening) (o : Priority) (paid : Nat) :
    (∀ x y, posts d o paid x → posts d o paid y → x = y) ↔
      settledBySource d.sanctions (paid - d.ordinary.total) := by
  rw [← (lastInLine d.ordinary paid o).2,← fixed_iff]
  constructor
  · intro all
    obtain ⟨x,h⟩ := realizable d o paid
    exact ⟨x.sanctions,h.2.1,fun t v => congrArg Report.sanctions
      (all {x with sanctions := t} x ⟨h.1,v,h.2.2⟩ h)⟩
  rintro ⟨s,_,unique⟩ ⟨a,b,c⟩ ⟨e,f,g⟩ ⟨x,y,z⟩ ⟨u,v,w⟩
  exact Report.mk.injEq .. |>.mpr ⟨x.trans u.symm,(unique _ y).trans (unique _ v).symm,z.trans w.symm⟩

end Obligations.Audit.BookQueue
