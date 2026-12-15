import Audit.BookPortfolioLedger
namespace Obligations.Audit.BookFill
open Consistency Composition BookReadings BookChronology BookSuretyPayment
variable {H I : Type} {r : Profile}
namespace Portfolio
variable (p : I → SectionPlan H r) (links : Links I)
variable (scope : (I → H) → Prop)

def combined : Model (I → H) Profile ((i : I) × (p i).Rule) ((i : I) × (p i).Claim)
    (Answers p → Prop) (Answers p) where
  admissible a := a.reading = r ∧ scope a.history
  possible a y := agree p links y ∧
    ∀ i, (p i).model.possible ((p i).view (a.history i)) (y i)
  derives a rule claim pred := ∃ i n c f, rule = ⟨i,n⟩ ∧ claim = ⟨i,c⟩ ∧
    (p i).model.derives ((p i).view (a.history i)) n c f ∧
    pred = fun y => (p i).model.satisfies (y i) c f
  satisfies y _ pred := pred y
  gap a claim := (p claim.1).model.gap ((p claim.1).view (a.history claim.1)) claim.2

theorem gap_iff (a : Assessment (I → H) Profile) (i : I) (c : (p i).Claim) :
    (combined p links scope).gap a ⟨i,c⟩ ↔ (p i).model.gap ((p i).view (a.history i)) c := Iff.rfl

theorem witness_iff (a : Assessment (I → H) Profile) (y : Answers p) :
    Witness (combined p links scope) a y ↔ agree p links y ∧
      ∀ i, Witness (p i).model ((p i).view (a.history i)) (y i) := by
  constructor
  · rintro ⟨⟨same,poss⟩,all⟩
    refine ⟨same,fun i => ⟨poss i,?_⟩⟩
    intro n c f d
    exact all ⟨i,n⟩ ⟨i,c⟩ (fun z => (p i).model.satisfies (z i) c f) ⟨i,n,c,f,rfl,rfl,d,rfl⟩
  rintro ⟨same,w⟩
  refine ⟨⟨same,fun i => (w i).1⟩,?_⟩
  rintro _ _ _ ⟨i,n,c,f,rfl,rfl,d,rfl⟩
  exact (w i).2 n c f d

theorem joint_iff :
    JointlyRealizable (combined p links scope) ↔ ∀ h, scope h → consistent p links h := by
  constructor
  · intro joint h ok
    let a : Assessment (I → H) Profile := ⟨h,⟨0,0⟩,⟨0,0⟩,r⟩
    obtain ⟨y,w⟩ := joint a ⟨rfl,ok⟩
    exact (simultaneous p links h).mp ⟨y,(witness_iff p links scope a y).mp w⟩
  intro test a valid
  obtain ⟨y,w⟩ := (simultaneous p links a.history).mpr (test _ valid.2)
  exact ⟨y,(witness_iff p links scope a y).mpr w⟩

end Portfolio
end Obligations.Audit.BookFill
