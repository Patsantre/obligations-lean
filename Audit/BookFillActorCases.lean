import Audit.BookFillActorJoint
namespace Obligations.Audit.BookFill.ChargeTests
open Surety BookReadings BookSanctionTests BookChronology PerformanceActors Consistency
open BookPaymentLiabilityTests (c)
open BookSuretyPayment (last)
local notation "Q" => ctx policy

def worker (role : Role) (direct : Option String) : PerformerConsistency.History String String :=
  let r := sourceFile.ref
  let yes := ClaimTransfer.Statutory.Evidence.decided true r.occurred
  ⟨{ref := r,id := "действие",performer := "И",when := r.occurred,
    service := {contract := r.contract,duty := r.duty,debtor := r.debtor,performer := "И",role := role,
                starts := r.occurred,established := yes},
    inPerformance := yes,causedBreach := yes,directRule := direct.map (fun k => ⟨k,r,"И",yes⟩)},direct⟩

def staff := worker .employee none
def delegate := worker (.thirdParty .creditorKnewOrShouldKnow) none
def special := worker (.thirdParty .creditorKnewOrShouldKnow) (some "специальное основание")
def evidence (wrong : Bool) (_ : Moment) : Responsibility.Facts String :=
  {wrongful := .decided wrong ⟨2,0⟩,inBusiness := .decided false ⟨2,0⟩,
   grade := some (⟨2,0⟩,.ordinaryNegligence)}

theorem fault_valid (wrong : Bool) : faultOK Q (evidence wrong) none :=
  ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩

theorem staff_valid : actorOK Q staff :=
  ⟨rfl,rfl,rfl,rfl,by decide,by decide,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,trivial⟩

theorem delegate_valid : actorOK Q delegate :=
  ⟨rfl,rfl,rfl,rfl,by decide,by decide,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,by decide,rfl⟩

theorem special_valid : actorOK Q special :=
  ⟨rfl,rfl,rfl,rfl,by decide,by decide,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,by decide,rfl,rfl,true,rfl,rfl⟩

theorem staff_days : examined Q (evidence true) none (found Q (evidence true) none) = billed Q := by
  apply (daily ..).mpr
  refine ⟨rfl,?_⟩
  intro d a b
  change 2 < d at a
  change d ≤ 4 at b
  rcases (show d = 3 ∨ d = 4 by omega) with rfl|rfl <;> rfl

theorem staff_link : connected Q staff (evidence true) none := by
  obtain ⟨a,w⟩ := PerformerConsistency.actor_realizable _ staff_valid
  exact ⟨⟨a,w,congrArg Attribution.claim w.1⟩,staff_days⟩

theorem delegate_link : connected Q delegate (evidence true) none := by
  obtain ⟨a,w⟩ := PerformerConsistency.actor_realizable _ delegate_valid
  exact ⟨⟨a,w,congrArg Attribution.claim w.1⟩,staff_days⟩

theorem wrong_party (wrong : Bool) : ¬connected Q special (evidence wrong) none := by
  rintro ⟨⟨a,w,e⟩,_⟩
  have eq := congrArg (fun r : Attribution String String => r.claim.debtor) w.1
  change a.claim.debtor = "И" at eq
  rw [e] at eq
  exact (by decide : (BookSanctions.file Q).ref.debtor ≠ "И") eq

theorem excused (u : PerformerConsistency.History String String) : ¬connected Q u (evidence false) none := by
  rintro ⟨_,e⟩
  have h := congrArg Prod.fst e
  change Penalty.Liability.excused = .liable at h
  cases h

end Obligations.Audit.BookFill.ChargeTests
