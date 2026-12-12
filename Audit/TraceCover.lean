import Audit.GuaranteeCoverConsistency
import Obligations.GuaranteeVariation
import Audit.JointComposition

namespace Obligations.Audit.TraceCover
open Consistency Composition IndependentGuarantee Variation GuaranteeCoverConsistency

variable {K P : Type}

def payment (b : PaymentBasis K P) : Payment :=
  if b.compensable then ⟨b.receipt.quantity,b.conforming,b.permission,b.rules⟩
  else ⟨b.receipt.quantity,0,0,{proper := .none}⟩

def answer (b : PaymentBasis K P) := (b.parts,b.receipt.quantity - b.line.reimbursable)

theorem split (b : PaymentBasis K P) :
    justified (payment b) b.parts := by
  apply (split_iff ..).mpr
  cases h : b.compensable
  · simp [payment,PaymentBasis.parts,h,Cover.Rules.performance,Cover.Share.amount]
  · simp [payment,PaymentBasis.parts,h]

theorem exact (b : PaymentBasis K P) (known : Moment) :
    Witness model ⟨payment b,b.atTime,known,()⟩ (answer b) := by
  obtain ⟨⟨p,n⟩,w⟩ := cover_realizable ⟨payment b,b.atTime,known,()⟩ trivial
  have eq : p = b.parts := ((split_iff _ _).mp w.1.1).trans ((split_iff _ _).mp (split b)).symm
  subst p
  have e : (payment b).paid = b.receipt.quantity := by unfold payment; split <;> rfl
  have sum : b.line.reimbursable + n = (payment b).paid := w.1.2
  have ne : b.receipt.quantity - b.line.reimbursable = n := by omega
  unfold answer
  rw [ne]
  exact w

def totals (xs : List (PaymentBasis K P)) (t : Cover.Parts) :=
  xs.foldl (fun (v : Cover.Parts) b =>
    let p := b.parts
    Cover.Parts.mk (v.proper + p.proper) (v.byAgreement + p.byAgreement)
      (v.byConsent + p.byConsent)) t

def sum (xs : List (RecoveryLine K)) : Nat :=
  (xs.map RecoveryLine.reimbursable).foldr (· + ·) 0

theorem sumRows (xs : List (PaymentBasis K P)) (t : Cover.Parts) :
    let p := totals xs t
    p.proper + p.byAgreement + p.byConsent =
      t.proper + t.byAgreement + t.byConsent + sum (xs.map PaymentBasis.line) := by
  induction xs generalizing t with
  | nil => simp [totals,sum]
  | cons b xs ih =>
    let u : Cover.Parts := ⟨t.proper+b.parts.proper,t.byAgreement+b.parts.byAgreement,
      t.byConsent+b.parts.byConsent⟩
    have e : sum ((b :: xs).map PaymentBasis.line) =
        b.line.reimbursable + sum (xs.map PaymentBasis.line) := rfl
    change (totals xs u).proper + (totals xs u).byAgreement + (totals xs u).byConsent = _
    rw [ih u,e]
    simp only [u,PaymentBasis.line]
    omega

theorem allRows (tr : RecoveryTrace K P) (known : Moment) :
    tr.result.regular + tr.result.byAgreement + tr.result.bySeparatePermission = sum tr.result.outlays ∧
    ∀ b ∈ tr.payments, Witness model ⟨payment b,b.atTime,known,()⟩ (answer b) ∧
      b.line ∈ tr.result.outlays := by
  constructor
  · exact (sumRows tr.payments ⟨0,0,0⟩).trans (Nat.zero_add _)
  · intro b m
    exact ⟨exact b known,List.mem_map.mpr ⟨b,m,rfl⟩⟩

theorem trace [DecidableEq K] [DecidableEq P] (f : File K P) (m : Recourse K P) (t : Moment)
    (r : Recovery P K) : f.performanceRecovery m t = .ok r ↔
      ∃ tr, f.recoveryTrace m t false = .ok tr ∧ r = tr.result := by
  unfold File.performanceRecovery
  cases f.recoveryTrace m t false <;> simp [Except.map,eq_comm]

end Obligations.Audit.TraceCover
