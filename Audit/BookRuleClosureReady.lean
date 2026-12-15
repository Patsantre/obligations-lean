import Audit.BookRuleClosureValue
import Audit.BookJointRecordsComplete
namespace Obligations.Audit.BookRuleClosure
open PaymentAllocation BookImpute BookSeller BookLodgeClaims BookLodgeScale
open BookEarlySale (awardDue awardData allocation junior)
open BookJointRecords Consistency Composition
open BookLodgeTrace (good)
set_option maxRecDepth 4096
set_option maxHeartbeats 3000000

variable (h : Dossier) (w : Scenario) (c : Context) (u : Outcome)

def ready :=
  w ∈ h.versions ∧ w.1 ≤ 150 ∧ (h.edit.face-1100) % 1000 = 0 ∧ h.cash < h.edit.face-100 ∧
  allowed h.paid h.item ∧ proper h.file ∧
  ∃ o, choose w.2 = .ok o ∧ h.file.principal ≤ capacity (due h) o

def realizes := possible h c u ∧ u.version = w

theorem ready105 : ready h w ↔ ∃ u, realizes h w c u := by
  constructor
  · rintro ⟨mem,k,amount,limit,a,f,o,x,b⟩
    let m := factor (due h) h.file.principal o
    have live : junior h.edit h.cash < 1000 := by
      have := h.edit.funded
      change min 1000 (h.cash - (h.edit.face - 1100)) < 1000
      omega
    obtain ⟨s,r,g⟩ := (feasible105 h.paid h.item c.part c.objected c.intact c.yes c.seq h.edit
      h.cash w.1 h.file w.2 m).mpr
        ⟨factor_pos ..,k,(priceCriterion _).mpr amount,live,a,f,o,x,b,Nat.dvd_refl m⟩
    let v : Outcome := ⟨w,⟨m,s,r⟩⟩
    have ok : valid h c v := ⟨mem,g⟩
    exact ⟨v,⟨ok,linked105 _ _ _ ok⟩,rfl⟩
  rintro ⟨v,⟨⟨mem,g⟩,_⟩,rfl⟩
  obtain ⟨_,k,p,live,a,f,o,x,b,_⟩ := (feasible105 h.paid h.item c.part c.objected c.intact
    c.yes c.seq h.edit h.cash v.version.1 h.file v.version.2 v.answer.multiplier).mp ⟨_,_,g⟩
  exact ⟨mem,k,(priceCriterion _).mp p,BookEarlySale.readyToSell _ _ live,a,f,o,x,b⟩

theorem input105 : explain h [] = none ↔ ∃ w, ready h w := by
  rw [explain105 h BookJointRecords.standard]
  constructor
  · rintro ⟨v,ok,_⟩
    exact ⟨v.version,(ready105 _ _ BookJointRecords.standard).mpr ⟨v,ok,rfl⟩⟩
  rintro ⟨z,r⟩
  obtain ⟨v,ok,_⟩ := (ready105 _ _ BookJointRecords.standard).mp r
  exact ⟨v,ok,by simp [agrees]⟩

end Obligations.Audit.BookRuleClosure
