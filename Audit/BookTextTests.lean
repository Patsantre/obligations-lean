import Audit.BookTextTable
namespace Obligations.Audit.BookText

def crane (_ : Unit) (a d : Nat) (s : Situation) :=
  a = 1 ∧ d = 7 ∧ s = .unsuitableCrane

def warning : Event Nat Nat := ⟨1,7,.performance,.warn⟩
def silence (e : Event Nat Nat) (c : Content (Event Nat Nat)) := c = .refrain e

theorem same_event : ¬ ∃ seen, satisfies (combined (silence warning) crane) seen := by
  rw [possible]
  exact fun h => h ⟨warning,.inr ⟨(),1,7,_,⟨rfl,rfl,rfl⟩,rfl⟩,.inl rfl⟩

theorem distinct_event (e : Event Nat Nat) (ne : e ≠ warning) :
    ∃ seen, satisfies (combined (silence e) crane) seen := by
  rw [possible,conflict_exact]
  rintro (⟨_,bad,_⟩|⟨_,_,_,_,⟨rfl,rfl,rfl⟩,h⟩)
  · cases bad
  · exact ne (Content.refrain.inj h).symm

theorem missed_warning : ¬ satisfies (additional crane) (fun _ => False) ∧
    ∃ seen, satisfies (additional crane) seen :=
  ⟨breach _ _ warning ⟨(),1,7,_,⟨rfl,rfl,rfl⟩,rfl⟩ id,(possible _).mpr (internal _)⟩

theorem pledge_after_end (a d : Nat) (seen : Event Nat Nat → Prop)
    (pledged : seen ⟨a,d,.afterEnd,.pledge⟩) :
    ¬ Content.Respected seen (task a d .pendingReturn) := fun h => h pledged

end Obligations.Audit.BookText
