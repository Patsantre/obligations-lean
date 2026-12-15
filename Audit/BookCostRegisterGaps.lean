import Audit.BookCostRegisterCore
namespace Obligations.Audit.BookCostRegister
open PerformanceCosts BookTerms
variable {I : Type} (d : Evidence I) (missing : I → Source → Prop)

def extendsKnown (v : Evidence I) :=
  ∀ i s, ¬ missing i s → v i s = d i s

def stable (o : I → Role) :=
  consistent d o ∧ ∀ v, extendsKnown d missing v → ¬ collision v → consistent v o

theorem stableExact (empty : ∀ i s, missing i s → d i s = none) (o : I → Role) :
    stable d missing o ↔ consistent d o ∧
      ∀ i s, missing i s → ∃ t r, d i t = some r := by
  constructor
  · rintro ⟨ok,safe⟩
    refine ⟨ok,?_⟩
    intro i s gap
    letI := Classical.propDecidable
    by_cases yes : ∃ t r, d i t = some r
    · exact yes
    have nil (t) : d i t = none := by
      cases e : d i t with
      | none => rfl
      | some r => exact False.elim (yes ⟨t,r,e⟩)
    let v : Evidence I := fun j t => if j = i ∧ t = s then some .creditor else d j t
    have known : extendsKnown d missing v := by
      intro j t no
      dsimp only [v]
      split
      · next h => exact False.elim (no (h.1.symm ▸ h.2.symm ▸ gap))
      rfl
    have cleanV : ¬ collision v := by
      rintro ⟨j,u,t,a,b⟩
      by_cases h : j = i
      · subst j
        simp [v,nil] at a
      simp [v,h] at a b
      exact (assignment_exact d).mp ⟨o,ok⟩ ⟨j,u,t,a,b⟩
    have c := safe v known cleanV i .creditor (.inl ⟨s,by simp [v]⟩)
    cases c.symm.trans (ok i _ (.inr ⟨nil,rfl⟩))
  rintro ⟨ok,guard⟩
  refine ⟨ok,?_⟩
  intro v known good i r a
  obtain ⟨y,hy⟩ := (assignment_exact v).mpr good
  by_cases gap : ∃ s, missing i s
  · obtain ⟨s,m⟩ := gap
    obtain ⟨t,b,e⟩ := guard i s m
    have k : ¬ missing i t := fun h => by cases (empty i t h).symm.trans e
    exact (ok i _ (.inl ⟨t,e⟩)).trans
      ((hy i b (.inl ⟨t,(known i t k).trans e⟩)).symm.trans (hy i r a))
  have same (t) := known i t (fun h => gap ⟨t,h⟩)
  apply ok
  unfold assigns at *
  simpa only [same] using a

end Obligations.Audit.BookCostRegister
