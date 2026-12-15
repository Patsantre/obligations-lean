import Audit.BookRuleClosureRules
namespace Obligations.Audit.BookRuleClosure
open PaymentAllocation BookImpute BookSeller BookLodgeClaims BookLodgeScale
open BookEarlySale (awardDue awardData allocation junior)
open BookJointRecords Consistency Composition
open BookLodgeTrace (good)
set_option maxRecDepth 4096
set_option maxHeartbeats 3000000

variable (h : Dossier) (w : Scenario) (c : Context) (u : Outcome)

def rules : Model Context Unit Source Unit Record Outcome where
  admissible a := a = closing h a.history
  possible a := realizes h w a.history
  derives _ i _ := Rule h w i
  satisfies v _ q := accepts h q v = true
  gap _ _ := False

theorem witness105 : Witness (rules h w) (closing h c) u ↔ realizes h w c u := by
  exact ⟨And.left,fun g => ⟨g,fun i _ q => sound105 h w c u g i q⟩⟩

theorem joint105 : JointlyRealizable (rules h w) ↔ ready h w := by
  constructor
  · intro a
    obtain ⟨v,g⟩ := a (closing h BookJointRecords.standard) rfl
    exact (ready105 h w BookJointRecords.standard).mpr ⟨v,g.1⟩
  intro a t _
  obtain ⟨v,g⟩ := (ready105 h w t.history).mp a
  exact ⟨v,g,fun i _ q => sound105 h w t.history v g i q⟩

theorem active105 (a : ready h w) (i : Source) : ∃ q, Rule h w i q := by
  obtain ⟨v,⟨g,t⟩,rfl⟩ := (ready105 h w BookJointRecords.standard).mp a
  have ph := (balance105 _ _ _ g).1
  obtain ⟨award,o,x,_,law⟩ := t
  cases i with
  | credit => exact ⟨_,.credit⟩
  | remaining => exact ⟨_,.remaining _ award⟩
  | stage => exact ⟨_,.stage _ award⟩
  | order => exact ⟨_,.order _ x⟩
  | phase => exact ⟨_,.phase _ ph⟩
  | figure j => exact ⟨_,.figure j _ _ v.answer.result.posted o g.2.1 x ph law.1⟩
  | total => exact ⟨_,.total⟩

theorem closure105 (a : ready h w) :
    JointlyRealizable (rules h w) ∧ Compatible (rules h w) ∧
    (∀ i, ∃ q, Rule h w i q) ∧
    ∀ t v, realizes h w t v → ∀ i q, Rule h w i q → accepts h q v = true := by
  have g := (joint105 h w).mpr a
  exact ⟨g,joint_implies_compatible _ g,active105 h w a,fun t v => sound105 h w t v⟩

theorem records105 (qs : List Record) :
    JointlyRealizable (BookJointRecords.model h qs) ↔
      ∃ z v, ready h z ∧ Witness (rules h z) (closing h c) v ∧ agrees h qs v := by
  rw [BookJointRecords.joint105,explain105 h c]
  constructor
  · rintro ⟨v,g,a⟩
    have r : realizes h v.version c v := ⟨g,rfl⟩
    exact ⟨v.version,v,(ready105 _ _ c).mpr ⟨v,r⟩,(witness105 ..).mpr r,a⟩
  rintro ⟨z,v,_,x,a⟩
  exact ⟨v,((witness105 ..).mp x).1,a⟩

end Obligations.Audit.BookRuleClosure
