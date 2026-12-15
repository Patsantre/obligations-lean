import Audit.BookFindingPast
namespace Obligations.Audit.BookFinding
open IndependentGuarantee.BeneficiaryLiability
set_option maxRecDepth 8192
set_option maxHeartbeats 3000000
open IndependentGuarantee.Variation
open IndependentGuarantee.Presentation (Filing)
variable {Key Party : Type} [DecidableEq Key] [DecidableEq Party]

variable (f : IndependentGuarantee.Variation.File Key Party) (m : Recourse Key Party)
  (d : Dossier Key Party) (asOf : Moment)

theorem archive_iff (fs ys more : List Finding) (eq : equivalent (more ++ fs) ys)
    (safe : ∀ b ∈ more, byTime b.knownAt asOf = true →
      ∃ a ∈ fs, byTime a.knownAt asOf = true ∧ b.knownAt.before a.knownAt = true)
    (z : Award Party Key) :
    assess f m {d with findings := fs} asOf = .ok z ↔
    assess f m {d with findings := ys} asOf = .ok z := by
  have h : old fs more asOf := by
    intro b hb
    obtain ⟨mb,seen⟩ := (visible_iff ..).mp hb
    obtain ⟨a,ma,ok,earlier⟩ := safe b mb seen
    refine ⟨a,(visible_iff ..).mpr ⟨ma,ok⟩,?_,earlier⟩
    simp [Surety.Moment.before] at earlier ⊢
    omega
  exact (result_iff f m d asOf (past h) z).trans (award_iff f m d asOf eq z)

theorem future (fs later : List Finding)
    (after : ∀ b ∈ later, asOf.before b.knownAt = true) (z : Award Party Key) :
    assess f m {d with findings := fs} asOf = .ok z ↔
    assess f m {d with findings := later ++ fs} asOf = .ok z := by
  apply result_iff f m d asOf _ z
  apply past
  intro b hb
  obtain ⟨m,t⟩ := (visible_iff ..).mp hb
  simp [byTime,after b m] at t

theorem repeated (fs : List Finding) (a b : Finding) (m₀ : a ∈ fs)
    (date : b.knownAt = a.knownAt) (eq : same a b) (z : Award Party Key) :
    assess f m {d with findings := fs} asOf = .ok z ↔
    assess f m {d with findings := b :: fs} asOf = .ok z :=
  result_iff f m d asOf (repeatEntry fs a b m₀ date eq asOf) z

end Obligations.Audit.BookFinding
