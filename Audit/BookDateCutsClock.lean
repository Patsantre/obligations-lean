import Audit.BookDateCutsFile
namespace Obligations.Audit.BookDateCuts
open ClaimTransfer ClaimTransfer.Future ClaimTransfer.Formality
open BookAssetCuts BookPaperCuts BookAssentCuts
open Surety (Moment)
set_option maxHeartbeats 6000000
set_option maxRecDepth 8192
set_option quotPrecheck false

def marked (fixed known moment viewed : Nat) :=
  (evidence fixed known).identifies 92 101 (.register 9) (tick moment) (tick viewed)

theorem visible (fixed known moment viewed : Nat) :
    marked fixed known moment viewed = .ok true ↔
      fixed ≤ moment ∧ fixed ≤ known ∧ known ≤ viewed := by
  by_cases a : moment < fixed <;> by_cases b : known < fixed <;> by_cases c : viewed < known <;>
    simp [marked,evidence,Register.identifies,tick,Moment.before,List.filter,a,b,c,bind,Except.bind,
      pure,Except.pure,throw,MonadExceptOf.throw,List.eraseDups,List.eraseDups.loop] <;> omega

def calendar : Register Nat :=
  {completeThrough := ⟨12,0⟩,designations := [⟨1,2,3,⟨6,0⟩,⟨10,0⟩⟩]}
theorem translate (m v : Nat) :
    marked 2 6 m v = calendar.identifies 1 3 (.register 2) ⟨m+4,0⟩ ⟨v+4,0⟩ := by
  have a : (m+4 < 6) ↔ m < 2 := by omega
  have b : (v+4 < 10) ↔ v < 6 := by omega
  by_cases u : m < 2 <;> by_cases w : v < 6 <;>
    simp [marked,evidence,calendar,Register.identifies,tick,Moment.before,a,b,List.filter,u,w,
      List.eraseDups,List.eraseDups.loop] <;> rfl

theorem delayed :
    marked 2 6 3 4 = .error .identityEvidence ∧
    marked 2 6 3 7 = .ok true ∧ marked 2 6 1 7 = .error .identityEvidence := by
  rw [translate,translate,translate]
  exact BookTriggerDate.delayedEvidence

theorem scheduled (k : Nat) :
    (resale k).scheduled purchased (evidence 2 6) last = .ok (some (tick (max 1 k))) := by
  rw [Deal.scheduledByDate (resale k) purchased (evidence 2 6) last (some (tick k)) rfl rfl]
  simp [resale,purchased,Future.later,tick,Moment.before]
  split <;> simp_all <;> omega

theorem acquiredFirst (k x : Nat)
    (h : (resale k).scheduled purchased (evidence 2 6) last = .ok (some (tick x))) :
    1 ≤ x ∧ (x = 1 ∨ k = x) := by
  have a := scheduledAfterAcquisition _ _ _ _ _ h
  rw [scheduled] at h
  simp [purchased,tick,Moment.before] at a h
  omega

end Obligations.Audit.BookDateCuts
