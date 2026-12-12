import Audit.RecourseAllocation

namespace Obligations.Audit.RecourseLossBalance
open Consistency PluralObligation Recourse RecourseAllocation RecourseAllocation.Reimbursement

/-- Совокупное бремя включает деньги, полученные до установления потери. -/
def burden (shares : Division n face) (failed : Fin n) (missing : Nat) (i : Fin n) :=
  if i = failed then shares.amount i - missing else shares.amount i + missing / (n-1)

theorem burden_total (shares : Division n face) (failed : Fin n) (missing : Nat)
    (within : missing ≤ shares.amount failed) (multiple : 2 ≤ n) (divides : missing % (n-1) = 0) :
    sumMembers n (burden shares failed missing) = face := by
  let base := fun i => if i = failed then shares.amount failed - missing else shares.amount i
  let extra := fun i => if i = failed then 0 else missing / (n-1)
  have decomposition : burden shares failed missing = fun i => base i + extra i := by
    funext i
    by_cases h : i = failed <;> simp [h,burden,base,extra]
  have sum := sum_add base extra
  have loss := RecourseConsistency.loss_conserved failed missing multiple divides
  change sumMembers n extra = missing at loss
  have original := replaced_sum failed shares.amount (shares.amount failed - missing)
  change sumMembers n base + _ = _ at original
  rw [shares.covers] at original
  rw [decomposition,sum]
  omega

/-- В деле с установленной потерей учитываются прежний платёж выбывшего,
собственная доля исполнившего и все незакрытые регрессные требования. -/
theorem witness_conservation (a : Assessment (RecourseConsistency.History P n face) Unit)
    (w : Composition.Witness RecourseConsistency.model a o)
    (failed : Fin n) (distinct : failed ≠ a.history.payer) (missing : Nat)
    (within : missing ≤ a.history.shares.amount failed)
    (loss : a.history.recovery = .loss failed distinct missing within)
    (multiple : 2 ≤ n) (divides : missing % (n-1) = 0)
    (own : a.history.reimbursed a.history.payer = 0)
    (prior : a.history.reimbursed failed + missing = a.history.shares.amount failed)
    (bounded : ∀ i, a.history.reimbursed i ≤ burden a.history.shares failed missing i) :
    (∀ i, ∃ v, o.internalBalance i = some v) ∧
    sumMembers n (fun i => (o.internalBalance i).getD 0) + sumMembers n a.history.reimbursed +
      burden a.history.shares failed missing a.history.payer = face := by
  let h := a.history
  let cost := burden h.shares failed missing
  let held := fun i => if i = h.payer then cost i else h.reimbursed i
  have net (i) : o.internalBalance i = some (cost i - held i) := by
    have value := w.1.2.2.2.1 i
    rw [RecourseConsistency.scheduled_eq,loss] at value
    by_cases p : i = h.payer
    · simpa [p,h,Recovery.gross,held] using value
    · by_cases f : i = failed
      · subst i
        have zero : a.history.shares.amount failed - missing - a.history.reimbursed failed = 0 := by omega
        simpa [cost,h,burden,held,distinct,Recovery.gross,zero] using value
      · simpa [cost,h,burden,held,p,f,Recovery.gross,divides] using value
  refine ⟨fun i => ⟨_,net i⟩,?_⟩
  have bounds (i) : held i ≤ cost i := by
    by_cases p : i = h.payer <;> simp [held,p,bounded]
  have sum := sum_remainder held cost bounds
  have replace := replaced_sum h.payer h.reimbursed (cost h.payer)
  have same : held = fun i => if i = h.payer then cost h.payer else h.reimbursed i := by
    funext i
    by_cases p : i = h.payer <;> simp [p,held]
  rw [← same] at replace
  change h.reimbursed h.payer = 0 at own
  rw [own] at replace
  have all := burden_total h.shares failed missing within multiple divides
  change sumMembers n cost = face at all
  simp only [net,Option.getD_some]
  change sumMembers n (fun i => cost i - held i) + sumMembers n h.reimbursed + cost h.payer = face
  omega

theorem gap_at (a : Assessment (RecourseConsistency.History P n face) Unit)
    (w : Composition.Witness RecourseConsistency.model a o)
    (failed : Fin n) (distinct : failed ≠ a.history.payer) (missing : Nat)
    (within : missing ≤ a.history.shares.amount failed)
    (loss : a.history.recovery = .loss failed distinct missing within) (i : Fin n) :
    (RecourseConsistency.model.gap a i ↔ i ≠ a.history.payer ∧ i ≠ failed ∧ missing % (n-1) ≠ 0) ∧
      (o.internalBalance i = none ↔ RecourseConsistency.model.gap a i) := by
  have value := w.1.2.2.2.1 i
  unfold RecourseConsistency.model
  simp only [RecourseConsistency.scheduled_eq,loss] at value ⊢
  rw [value]
  by_cases p : i = a.history.payer <;> by_cases f : i = failed <;> by_cases d : missing % (n-1) = 0 <;>
    simp [Recovery.gross,p,f,d,distinct]

private def members : Parties (Option (Fin 3)) 3 :=
  ⟨by decide,some,fun _ _ => Option.some.inj,none,fun _ => by simp⟩

private def file : Assessment (RecourseConsistency.History (Option (Fin 3)) 3 90) Unit :=
  ⟨⟨members,Division.equal 3 30,0,⟨1,0⟩,.loss 1 (by decide) 20 (by decide),
    fun i => if i = 1 then 10 else if i = 2 then 7 else 0⟩,⟨1,0⟩,⟨1,0⟩,()⟩

example : ∃ o, Composition.Witness RecourseConsistency.model file o ∧
    o.internalBalance 1 = some 0 ∧ o.internalBalance 2 = some 33 ∧
    burden file.history.shares 1 20 0 = 40 := by
  obtain ⟨o,w⟩ := RecourseConsistency.recourse_realizable file ⟨rfl,rfl⟩
  exact ⟨o,w,w.1.2.2.2.1 1,w.1.2.2.2.1 2,rfl⟩

end Obligations.Audit.RecourseLossBalance
