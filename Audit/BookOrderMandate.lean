import Audit.BookOrderRequired
namespace Obligations.Audit.BookFill.Sales.Timed.OrderAudit
open Consistency Composition BookReadings BookChronology Identity Events Surety Origin
variable {P I K : Type} [DecidableEq P]
namespace Timeline
variable {a : Archive P} {rows : List (Notice String)}
variable (ds : I → Draft a rows) (policy : Policy P)
    (vs : I → Input P) (edge : I → I → Bool) (ids : List I)
local notation "keysAt" => keyOf vs (reference ∘ vs)

variable (required : List Edge)

def orderedAudit (j : Journal String P) (rows : List (Notice String)) (vs : I → Input P)
    (edge : I → I → Bool) (ids : List I) (required : List Edge) :=
  if ready j rows vs ids then
    some (constrained (observedAt j rows vs (reference ∘ vs)) ids required &&
      mutually j rows vs ids edge)
  else none

def mandated :=
  ∃ (r : Relation) (ok : explains ds keysAt r), chronological r ∧
    (∀ e ∈ required, r e = true) ∧
    JointlyRealizable (Fixed.shared (chosen ds keysAt r ok) policy (fun i l => edge i l = true))

theorem mandated105 (h : filed ds policy vs) (cover : ∀ i, i ∈ ids) :
    orderedAudit a.journal rows vs edge ids required = some true ↔
      mandated ds policy vs edge required := by
  have readyNow : ready a.journal rows vs ids = true := by
    simp [ready,List.all_eq_true,read_filed ds policy vs h]
  have same : observedAt a.journal rows vs (reference ∘ vs) = observations ds keysAt := by
    funext i
    simp only [observedAt,details,readAt,read_filed ds policy vs h,observed,
      observations,observe,(h i).2.2.2.2.2.1,Option.getD]
  rw [orderedAudit,if_pos readyNow,Option.some.injEq,Bool.and_eq_true,same,
    constrained_exact,mutually_exact ds policy vs ids edge h cover]
  constructor
  · rintro ⟨⟨r,c,hits,req⟩,cons⟩
    refine ⟨r,fun i => hits i (cover i),c,req,?_⟩
    rw [Fixed.shared105,computed]
    exact cons
  rintro ⟨r,ok,c,req,j⟩
  rw [Fixed.shared105,computed] at j
  exact ⟨⟨r,c,fun i _ => ok i,req⟩,j⟩
end Timeline
end Obligations.Audit.BookFill.Sales.Timed.OrderAudit
