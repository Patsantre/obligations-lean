import Audit.TransferSharesJoint

namespace Obligations.Audit.TransferSharesJoint
open ClaimTransfer Priority TransferPriority TransferRun TransferReplay TransferDelta
open TransferShares
open TransferContinuation (Plan Result chain)
open Surety (Moment)
open Consistency Composition
variable {P : Type} [DecidableEq P]

variable (h : History P)
theorem check_iff : check h = true ↔ ∀ v ∈ rows h, ∃ x, risk h v = .ok (some x) := by
  unfold check
  rw [List.all_eq_true]
  apply forall_congr'
  intro v
  apply forall_congr'
  intro _
  cases risk h v with
  | error => simp [Except.toOption,Option.join]
  | ok x => cases x <;> simp [Except.toOption,Option.join]

theorem localRisk (ok : check h = true) (v : Wire P) (m : v ∈ rows h) :
    let x := (result h).assessment v
    Witness (TransferRisk.localModel P) ⟨input h v,v.time,h.seen,()⟩ x ∧
    risk h v = .ok (some x) ∧ x.earlier = h.book.prior.title ∧
    x.paidTo = (cash v).recipient ∧ x.amountPaid = (cash v).quantity := by
  obtain ⟨x,got⟩ := (check_iff h).mp ok v m
  have eq : (result h).assessment v = x := by simp [result,got,Except.toOption,Option.join]
  obtain ⟨w,details⟩ := TransferRisk.registered (input h v) v.time h.seen x got
  rw [TransferRisk.model,ParagraphSources.Applications.witness_iff,Family.witness_iff] at w
  dsimp only
  rw [eq]
  exact ⟨w.2 () trivial,got,details⟩

theorem personal (who : P) (nz : amount h.book.result who ≠ 0) :
    Witness (PersonalDefenceConsistency.model P Nat)
      ⟨claim h who,h.stop,h.seen,()⟩ (answers h who) := by
  have w := FormationClaims.registered (key h who) (amount h.book.result who)
    nz (h.defence who) (h.event who) h.stop
  rw [FormationClaims.model,ParagraphSources.Applications.witness_iff,Family.witness_iff] at w
  exact w.2 true trivial

variable (stop : Moment) (a : Assessment (History P) Unit)

theorem realize (ok : domain stop a) (good : check a.history = true) :
    Witness (model P stop) a (result a.history) := by
  obtain ⟨_,dateEq,seenEq,accepted⟩ := ok
  rw [model,DatedRegistry.exact,ParagraphSources.Applications.dated_iff]
  refine ⟨⟨(TransferShares.conserved _ _ _ _ _ _ accepted).1,rfl,
    fun v m => (localRisk _ good v m).2⟩,?_⟩
  rintro (v|⟨who,b⟩) active
  · change Witness (TransferRisk.localModel P) ⟨input a.history v,v.time,a.knownThrough,()⟩
      ((result a.history).assessment v)
    rw [seenEq]
    exact (localRisk _ good v active).1
  change Witness (PersonalDefenceConsistency.model P Nat)
    ⟨claim a.history who,stop,a.knownThrough,()⟩ (answers a.history who)
  rw [seenEq,← dateEq]
  exact personal _ who active

theorem admissible_iff : (model P stop).admissible a ↔ domain stop a ∧ check a.history = true := by
  constructor
  · rintro ⟨base,all⟩
    refine ⟨base,(check_iff _).mpr ?_⟩
    intro v m
    have valid := all (.inl v) m
    change (TransferRisk.localModel P).admissible
      ⟨input a.history v,v.time,a.knownThrough,()⟩ at valid
    rw [base.2.2.1] at valid
    obtain ⟨x,w⟩ := AssignmentRiskConsistency.risk_realizable _ valid
    exact ⟨x,w.2 () () (.report _) rfl⟩
  rintro ⟨base,good⟩
  refine ⟨base,?_⟩
  rintro (v|⟨who,b⟩) active
  · obtain ⟨x,got⟩ := (check_iff _).mp good v active
    change (TransferRisk.localModel P).admissible
      ⟨input a.history v,v.time,a.knownThrough,()⟩
    rw [base.2.2.1]
    exact AssignmentRiskConsistency.admissible_of_result _ _ _ _ got
  change a.knownThrough.before stop = false
  rw [base.2.2.1,← base.2.1]
  exact ((TransferShares.exact ..).mp base.2.2.2).1

theorem joint : JointlyRealizable (model P stop) := by
  intro t valid
  obtain ⟨ok,good⟩ := (admissible_iff _ _).mp valid
  exact ⟨result t.history,realize _ _ ok good⟩

end Obligations.Audit.TransferSharesJoint
