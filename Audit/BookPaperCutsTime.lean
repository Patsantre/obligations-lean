import Audit.BookPaperCutsFile
namespace Obligations.Audit.BookPaperCuts
open ClaimTransfer ClaimTransfer.Defences
open BookAssetCuts BookCessionPapers
open Surety (Moment)
set_option maxHeartbeats 6000000
set_option maxRecDepth 8192
set_option quotPrecheck false

def paidChain (b : Bool) := revise (chain b) [wire 1]
def hidden (x : Nat) := {ground x with learned := none}

theorem timeline (b : Bool) :
    (paidChain b).transfersAt last = .ok [firstStep,secondStep] ∧
    originalNoticeDates (paidChain b) last {} =
      .ok ⟨firstNotice (dates b),firstNotice (dates b)⟩ := by
  cases b <;> exact ⟨rfl,rfl⟩

theorem outcome (b : Bool) (x : Nat) :
    assess (paidChain b) (hidden x) 5 last =
      .ok (if survives (tick x) (firstNotice (dates b)) then .preserved else .laterGround) := by
  rw [originalUndiscovered (paidChain b) (hidden x) 5 last {} [firstStep,secondStep] rfl rfl (timeline b).1 rfl rfl rfl rfl rfl rfl rfl,
    (timeline b).2]
  change (do
      let admitted ← (NoticeDates.mk (firstNotice (dates b)) (firstNotice (dates b))).admits (tick x)
      return if admitted then Outcome.preserved else Outcome.laterGround) = _
  cases h : survives (tick x) (firstNotice (dates b)) <;>
    simp [NoticeDates.admits,h,bind,Except.bind,pure,Except.pure]

def judged (b : Bool) (ys ns : List Nat) :=
  (∀ x ∈ ys, assess (paidChain b) (hidden x) 5 last = .ok .preserved) ∧
  (∀ x ∈ ns, assess (paidChain b) (hidden x) 5 last = .ok .laterGround)

def accepted (b : Bool) (ys ns : List Nat) :=
  BookBoundary.check (ys.map tick) (ns.map tick) (dates b)

theorem exactDates (b : Bool) (ys ns : List Nat) :
    accepted b ys ns = true ↔ judged b ys ns := by
  rw [accepted,BookBoundary.check_iff]
  simp [BookBoundary.explains,judged,outcome]
  
theorem cutoff (b : Bool) (x : Nat) :
    survives (tick x) (firstNotice (dates b)) = true ↔ x ≤ if b then 2 else 4 := by
  rw [survivesFirstNotice]
  cases b <;> simp [dates,tick,Moment.before] <;> omega

theorem interval (b : Bool) (ys ns : List Nat) :
    accepted b ys ns = true ↔
      (∀ x ∈ ys, x ≤ (if b then 2 else 4)) ∧ (∀ x ∈ ns, (if b then 2 else 4) < x) := by
  rw [accepted,BookBoundary.check_iff]
  have neg (x : Nat) : survives (tick x) (firstNotice (dates b)) = false ↔ (if b then 2 else 4) < x := by
    rw [← Bool.not_eq_true,cutoff,Nat.not_le]
  simp [BookBoundary.explains,neg,cutoff]

end Obligations.Audit.BookPaperCuts
