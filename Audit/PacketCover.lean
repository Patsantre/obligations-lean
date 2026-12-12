import Audit.TraceCover
import Audit.GuaranteePacketConsistency
import Audit.IndependentGuaranteeConsistency

namespace Obligations.Audit.PacketCover
open Consistency Composition IndependentGuarantee Variation
open GuaranteePacketConsistency (PacketCase)
open IndependentGuaranteeConsistency (revisionModel)
open TraceCover (payment answer)

structure Dossier (K P : Type) where
  packet : PacketCase K P
  mandate : Recourse K P
  trace : RecoveryTrace K P
  basis : PaymentBasis K P

variable {K P : Type} [DecidableEq K] [DecidableEq P]

def packet : Projection (Dossier K P) Unit (PacketCase K P) Unit :=
  ⟨Dossier.packet,id⟩
def revision : Projection (Dossier K P) Unit (State K P) Unit :=
  ⟨fun h => h.trace.state,id⟩
def cover : Projection (Dossier K P) Unit GuaranteeCoverConsistency.Payment Unit :=
  ⟨fun h => payment h.basis,id⟩

/-- Дата оценки — сама выплата. Редакции по конкретному требованию
хранятся отдельно от общих редакций гарантии на эту дату. -/
def sourced (a : Assessment (Dossier K P) Unit) :=
  let h := a.history
  let q := h.packet
  let b := h.basis
  q.file.recoveryTrace h.mandate a.knownThrough false = .ok h.trace ∧
  b ∈ h.trace.payments ∧ b.atTime = a.cut ∧
  q.terms = h.trace.state.initial ∧ q.demandId = b.receipt.demand ∧
  b.presented = ⟨q.raw.demandAt q.filed,q.filed.withinDay⟩

def terms := Composition.model (GuaranteePacketConsistency.model (K := K) (P := P))
  revisionModel packet revision
  (fun a out versions =>
    let q := a.history.packet
    let s := a.history.trace.state
    out.1 = .ok (if q.terms.presentation.withinDeadline q.window.last q.filed then
      .complete q.filed q.received else .outsidePeriod) ∧
    out.2 = Examination.schedule q.file q.demandId a.cut ∧
    versions.1 = s.external a.cut ∧ versions.2 = s.internal a.cut a.knownThrough)

def joined := Composition.model (terms (K := K) (P := P)) GuaranteeCoverConsistency.model
  Projection.identity cover
  (fun a _ out => out = answer a.history.basis ∧ a.history.basis.line ∈ a.history.trace.result.outlays)

def model := {joined (K := K) (P := P) with
  admissible := fun a => (joined (K := K) (P := P)).admissible a ∧ sourced a}

variable (a : Assessment (Dossier K P) Unit)

theorem termsJoint : JointlyRealizable (terms (K := K) (P := P)) := by
  intro b ok
  obtain ⟨x,w⟩ := GuaranteePacketConsistency.packet_realizable (packet b) ok.1
  obtain ⟨y,v⟩ := IndependentGuaranteeConsistency.revision_realizable (revision b) ok.2
  obtain ⟨first,_⟩ := GuaranteePacketConsistency.packet_result b.history.packet b.cut ok.1
  refine ⟨(x,y),(Composition.witness_iff ..).mpr ⟨w,v,?_,?_,v.1⟩⟩
  · exact w.2 () () (.presentation _) first
  · exact w.2 () () (.review _) rfl

theorem joint : JointlyRealizable (model (K := K) (P := P)) := by
  intro b ok
  obtain ⟨x,w⟩ := termsJoint b ok.1.1
  have v := TraceCover.exact b.history.basis b.knownThrough
  rw [ok.2.2.2.1] at v
  have mem := ((TraceCover.allRows b.history.trace b.knownThrough).2 _ ok.2.2.1).2
  have h : Witness joined b (x,answer b.history.basis) :=
    (Composition.witness_iff ..).mpr ⟨w,v,rfl,mem⟩
  exact ⟨_,h⟩

theorem recovery (ok : model.admissible a) :
    a.history.packet.file.performanceRecovery a.history.mandate a.knownThrough =
      .ok a.history.trace.result :=
  (TraceCover.trace ..).mpr ⟨a.history.trace,ok.2.1,rfl⟩

theorem attached (out) (w : Witness model a out) :
    out.2 = answer a.history.basis ∧
      a.history.basis.line ∈ a.history.trace.result.outlays :=
  w.1.2.2

end Obligations.Audit.PacketCover
