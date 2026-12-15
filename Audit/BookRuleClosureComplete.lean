import Audit.BookRuleClosureModel
namespace Obligations.Audit.BookRuleClosure
open PaymentAllocation BookImpute BookSeller BookLodgeClaims BookLodgeScale
open BookEarlySale (awardDue awardData allocation junior)
open BookJointRecords Consistency Composition
open BookLodgeTrace (good)
set_option maxRecDepth 4096
set_option maxHeartbeats 3000000

variable (h : Dossier) (w : Scenario) (c : Context) (u : Outcome)

variable (d : Context) (v : Outcome)

theorem sameFacts (a : possible h c u) (b : possible h d v)
    (k : u.version.1 = v.version.1) (o : choose u.version.2 = choose v.version.2) :
    ∀ q, accepts h q u = accepts h q v := by
  obtain ⟨pos,_,_,_,_,cs⟩ := (refined105 ..).mp a.1.2
  obtain ⟨pos',_,_,_,_,cs'⟩ := (refined105 ..).mp b.1.2
  have other : consistent (rescale u.answer.multiplier h.file) v.version.2
      (units u.answer.multiplier (due h)) u.answer.result := by
    unfold consistent at *
    rw [o] at cs
    exact cs
  have eq := BookLodgeScale.agree _ _ _ _ _ pos pos' _ _ other cs'
  have ph := congrArg Result.phase eq
  change u.answer.result.phase = v.answer.result.phase at ph
  have cat : u.answer.category = v.answer.category := by
    rw [category _ _ _ a.1,category _ _ _ b.1,k]
  intro q
  cases q with
  | band j l z den =>
    have scale := congrArg (fun r => amount r j) eq
    simp only [changeUnits] at scale
    exact sameBand _ _ _ _ _ _ _ pos pos' scale
  | _ => simp [accepts,k,cat,o,ph]

theorem identify105 (a : possible h c u) (b : possible h d v) :
    (∀ q, accepts h q u = accepts h q v) ↔
      u.version.1 = v.version.1 ∧ choose u.version.2 = choose v.version.2 := by
  refine ⟨fun eq => ?_,fun z => sameFacts h c u d v a b z.1 z.2⟩
  obtain ⟨o,x,_⟩ := a.2.2
  obtain ⟨p,y,_⟩ := b.2.2
  have k := eq (.credit u.version.1 u.version.1)
  have z := eq (.order o)
  simp [accepts] at k
  simp [accepts,x,y,Except.toOption] at z
  exact ⟨Nat.le_antisymm k.1 k.2,by rw [x,y,z]⟩

theorem fixed105 (a : realizes h w c u) (b : realizes h w d v) :
    ∀ q, accepts h q u = accepts h q v := by
  apply (identify105 _ _ _ _ _ a.1 b.1).mpr
  rw [a.2,b.2]
  exact ⟨rfl,rfl⟩

theorem diagnosis105 (qs : List Record) :
    JointlyRealizable (BookJointRecords.model h qs) ↔
    ∃ z, ready h z ∧ ∀ t y, realizes h z t y → agrees h qs y := by
  rw [records105 h BookJointRecords.standard]
  constructor
  · rintro ⟨z,y,r,g,ok⟩
    refine ⟨z,r,fun t x p q m => ?_⟩
    rw [fixed105 _ _ _ _ _ _ p ((witness105 ..).mp g) q]
    exact ok q m
  rintro ⟨z,r,all⟩
  obtain ⟨y,g⟩ := (ready105 _ _ BookJointRecords.standard).mp r
  exact ⟨z,y,r,(witness105 ..).mpr g,all _ _ g⟩

end Obligations.Audit.BookRuleClosure
