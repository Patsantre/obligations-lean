import Audit.BookDiagnosisBank
namespace Obligations.Audit.BookDiagnosis.Bank
open Paragraphs BookReadings
open BookBankGap (Case input refs plan passes)
variable (c : Case) (delta : Int) (profile : Profile)
local notation "R" => refs c
local notation "P" => plan c (some delta)
local notation "Sol" => possible R P mark (scopeOf c) profile

def selectRows (loss charge : Bool) : Group :=
  (if loss then [⟨.security,19⟩] else []) ++ (if charge then [⟨.security,21⟩] else [])

def test (loss charge : Bool) := !(loss && charge) || passes c delta

theorem test_iff (loss charge : Bool) :
    test c delta loss charge = true ↔ Sol (selectRows loss charge) := by
  cases loss <;> cases charge
  · exact iff_of_true rfl (weaken R P mark _ profile (fun _ m => by cases m)
      (isolated c delta profile false))
  · exact iff_of_true rfl (isolated c delta profile true)
  · exact iff_of_true rfl (isolated c delta profile false)
  · exact (pair_iff c delta profile).symm

theorem arbitrary (g : Group) : Sol g ↔
    ((R false).number ∈ g → (R true).number ∈ g → passes c delta = true) := by
  constructor
  · intro h a b
    apply (pair_iff c delta profile).mp
    apply weaken R P mark _ profile _ h
    intro j m
    rcases List.mem_cons.mp m with rfl|m
    · exact a
    rcases List.mem_cons.mp m with rfl|m
    · exact b
    · cases m
  intro rule
  by_cases a : (R false).number ∈ g
  · by_cases b : (R true).number ∈ g
    · obtain ⟨w,k⟩ := (pair_iff c delta profile).mpr (rule a b)
      exact ⟨w,fun q _ => k q (by cases q.2; exact List.mem_cons_self ..; exact .tail _ (.head _))⟩
    obtain ⟨w,h⟩ := isolated c delta profile false
    refine ⟨w,?_⟩
    rintro ⟨u,i⟩ mem
    cases i
    · exact h (u,false) (List.mem_cons_self ..)
    · exact False.elim (b mem)
  obtain ⟨w,h⟩ := isolated c delta profile true
  refine ⟨w,?_⟩
  rintro ⟨u,i⟩ mem
  cases i
  · exact False.elim (a mem)
  · exact h (u,true) (List.mem_cons_self ..)

end Obligations.Audit.BookDiagnosis.Bank
