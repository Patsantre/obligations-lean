import Audit.BookTermsParts
import Audit.ThirdPartyConsistency
namespace Obligations.Audit.BookPayer
open Consistency Composition

open ThirdPartyPayment

/-- Специально установленный случай со с. 54, без распространения на любой интерес. -/
def author (o : Offer313) (neighbour : Bool) :=
  o.mustAccept || (o.otherwiseProper && !o.personalPerformanceRequired &&
    neighbour && o.performance == .money false && o.entrustment == .absent)

theorem extension (o : Offer313) (n : Bool) :
    author o n ≠ o.mustAccept ↔ n = true ∧ o.performance = .money false ∧
      o.otherwiseProper = true ∧ o.personalPerformanceRequired = false ∧
      o.entrustment = .absent ∧ o.riskOfLosingRightOnLevy = .absent := by
  by_cases hh : o.mustAccept = true
  · simp only [author,hh,Bool.true_or,ne_eq,not_true_eq_false,false_iff]
    rintro ⟨_,m,p,i,e,r⟩
    simp [Offer313.mustAccept,Offer313.overdueMoney,m,p,i,e,r] at hh
  have off := Bool.eq_false_iff.mpr hh
  simp only [author,off,Bool.false_or,ne_eq,Bool.not_eq_false,Bool.and_eq_true,
    Bool.not_eq_true',beq_iff_eq]
  constructor
  · rintro ⟨⟨⟨⟨p,i⟩,n⟩,m⟩,e⟩
    exact ⟨n,m,p,i,e,by simpa [Offer313.mustAccept,Offer313.overdueMoney,m,p,i,e] using off⟩
  rintro ⟨n,m,p,i,e,_⟩
  exact ⟨⟨⟨⟨p,i⟩,n⟩,m⟩,e⟩

theorem personal (o : Offer313) (n : Bool) (h : o.personalPerformanceRequired = true) :
    author o n = false ∧ o.creditorInDefault true = false := by
  simp [author,h,(personalPerformanceException o h true).1,(personalPerformanceException o h true).2]

theorem plenum (o : Offer313) (refused : Bool) :
    o.mustAccept = true ∧ refused = true ∧ o.creditorInDefault refused = false ↔
      o.mustAccept = true ∧ refused = true ∧ o.overdueMoney = false ∧
      o.entrustment ≠ .creditorKnewOrShouldKnow ∧
      o.riskOfLosingRightOnLevy ≠ .creditorKnewOrShouldKnow := by
  cases h : o.mustAccept <;> cases refused <;> simp [Offer313.creditorInDefault,h,and_assoc]

open PartialPerformance BookTerms
def requiredForPart (o : Offer313) (n : Bool) (d : Division) (r : Rule311) (x : Offer) :=
  author o n = true ∧ (assessed d r).MustAccept x

theorem joint_part (o : Offer313) (n : Bool) (d : Division) (r : Rule311) (x : Offer) :
    requiredForPart o n d r x ↔ author o n = true ∧ d = .divisible ∧ r.applies ∧
      x.IsPart ∧ ∃ s, r.permits s x := by
  rw [requiredForPart,(part_exact ..).1]
  rfl

theorem refusal (o : Offer313) (n : Bool) (d : Division) (r : Rule311) (x : Offer)
    (may : (assessed d r).MayRefuse x) : ¬ requiredForPart o n d r x :=
  fun h => exclusive d r x ⟨may,h.2⟩

end Obligations.Audit.BookPayer
