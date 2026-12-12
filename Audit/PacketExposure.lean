import Audit.PacketCover
import Audit.CoverArchive

namespace Obligations.Audit.PacketExposure
open Consistency Composition IndependentGuarantee Variation
open BeneficiaryLiability (Shares Victim)
open CoverArchive (Flow Output)
open PacketCover (Dossier)

structure Restoration where
  id : Nat
  atTime : Moment
  recipient : Victim
  amount : Nat

structure History (K P : Type) where
  file : Dossier K P
  attributable : Bool
  payableAnyway : Nat
  restorations : List Restoration := []
  evidence : Shares → Nat → Option Shares := fun _ _ => none

variable {K P : Type} [DecidableEq K] [DecidableEq P]

/-- Нулевой номер зарезервирован для исходной выплаты. Возвраты
берутся из уже сверенной выписки. Нечётные номера сохраняют повторы
документов о возмещении вреда отдельно от возвратов покрытия. -/
def returns : List (Reimbursement K) → List (DocumentArchive.Line Flow)
  | [] => []
  | r :: rs =>
    let flow := if r.payer = .principal then Flow.fromPrincipal else Flow.fromSurety
    ⟨⟨r.atTime,flow⟩,2 * (rs.length + 1),r.amount⟩ :: returns rs

def refund (r : Restoration) : DocumentArchive.Line Flow :=
  ⟨⟨r.atTime,if r.recipient = .guarantor then .toBank else .toPrincipal⟩,2*r.id+1,r.amount⟩

def archive (h : History K P) : CoverArchive.History :=
  ⟨h.file.basis.atTime,0,TraceCover.payment h.file.basis,h.attributable,h.payableAnyway,
    returns h.file.trace.credits ++ h.restorations.map refund,h.evidence⟩

def inputs (a : Assessment (History K P) Unit) : Assessment (Dossier K P) Unit :=
  ⟨a.history.file,a.history.file.basis.atTime,a.cut,()⟩

def adapted {A B N C F O : Type} (m : Model B Unit N C F O)
    (read : Assessment A Unit → Assessment B Unit) (domain : A → Prop) :
    Model A Unit N C F O where
  admissible a := m.admissible (read a) ∧ domain a.history
  possible a := m.possible (read a)
  derives a := m.derives (read a)
  satisfies := m.satisfies
  gap a := m.gap (read a)

def packet := adapted (PacketCover.model (K := K) (P := P)) inputs
  (fun h => h.file.trace.payments = [h.file.basis])

def projection : Projection (History K P) Unit CoverArchive.History Unit := ⟨archive,id⟩

def agree (a : Assessment (History K P) Unit) (p : Cover.Parts × Nat) (o : Output) :=
  ∀ t, t.before a.history.file.basis.atTime = false → a.cut.before t = false →
    ∃ x, o t = some x ∧ x.1 = p

def model := Composition.model (packet (K := K) (P := P)) CoverArchive.timeline
  Projection.identity projection (fun a l r => agree a l.2 r)

variable (a : Assessment (History K P) Unit)

theorem aligned (o) (w : Witness packet a o) (out)
    (v : Witness CoverArchive.timeline (projection a) out) : agree a o.2 out := by
  intro t after past
  obtain ⟨x,e,h⟩ := CoverArchive.atTime (projection a) out v t past
  have p := PacketCover.attached (inputs a) o w
  have left : Witness CoverExposure.base (CoverArchive.view (projection a) t) x :=
    ⟨h.1.1,h.2⟩
  have c := ((Composition.witness_iff ..).mp left).1
  obtain ⟨parts,total⟩ := CoverExposure.coverExact _ _ c
  have eq : (CoverArchive.view (projection a) t).history.payment =
      TraceCover.payment a.history.file.basis := by
    change (CoverArchive.snapshot (archive a.history) t).payment = _
    simp only [CoverArchive.snapshot,archive,after,if_false,Bool.false_eq_true]
  rw [eq] at parts total
  let b := a.history.file.basis
  have part : x.1.1 = b.parts := parts.trans
    ((GuaranteeCoverConsistency.split_iff _ _).mp (TraceCover.split b)).symm
  have amount : (TraceCover.payment b).paid = b.receipt.quantity := by
    unfold TraceCover.payment
    split <;> rfl
  rw [part,amount] at total
  refine ⟨x,e,?_⟩
  rw [p.1]
  apply Prod.ext
  · exact part
  · change x.1.2 = b.receipt.quantity - CoverExposure.gross b.parts
    omega

theorem joint : JointlyRealizable (model (K := K) (P := P)) := by
  intro b ok
  obtain ⟨o,w⟩ := PacketCover.joint (inputs b) ok.1.1
  obtain ⟨out,h⟩ := CoverArchive.joint (projection b) ok.2
  exact ⟨(o,out),(Composition.witness_iff ..).mpr ⟨w,h,aligned b o w out h⟩⟩

/-- При единственной выплате все три компонента покрытия и строка
расхода в архиве восстанавливаются из фактического результата расчёта. -/
theorem amounts (ok : model.admissible a) (o) (w : Witness model a o) :
    let h := a.history.file
    let r := h.trace.result
    h.packet.file.performanceRecovery h.mandate a.cut = .ok r ∧
    r.outlays = [h.basis.line] ∧
    ∀ t, t.before h.basis.atTime = false → a.cut.before t = false →
      ∃ x, o.2 t = some x ∧
        x.1.1 = ⟨r.regular,r.byAgreement,r.bySeparatePermission⟩ ∧
        x.1.2 + h.basis.line.reimbursable = h.basis.receipt.quantity := by
  obtain ⟨p,_,align⟩ := (Composition.witness_iff ..).mp w
  have one : a.history.file.trace.payments = [a.history.file.basis] := ok.1.2
  have eq := PacketCover.attached (inputs a) _ p
  let b := a.history.file.basis
  have bound : b.line.reimbursable ≤ b.receipt.quantity := by
    have le := CoverExposure.bound (TraceCover.payment b)
    have e : CoverExposure.assessed (TraceCover.payment b) = b.parts :=
      ((GuaranteeCoverConsistency.split_iff _ _).mp (TraceCover.split b)).symm
    have q : (TraceCover.payment b).paid = b.receipt.quantity := by
      unfold TraceCover.payment
      split <;> rfl
    unfold CoverExposure.limit at le
    rw [e,q] at le
    exact le
  refine ⟨PacketCover.recovery (inputs a) ok.1.1,?_,?_⟩
  · simp only [RecoveryTrace.result,one,List.map]
  · intro t after past
    obtain ⟨x,g,same⟩ := align t after past
    refine ⟨x,g,?_,?_⟩
    · rw [same,eq.1]
      simp only [RecoveryTrace.result,one,List.foldl,Nat.zero_add]
      rfl
    · rw [same,eq.1]
      exact Nat.sub_add_cancel bound

end Obligations.Audit.PacketExposure
