import Audit.OwnBalance
import Audit.CapitalClosing

namespace Obligations.Audit.OwnClosing
open Consistency Composition SettlementPaths
open IndependentGuarantee Variation Cover
open ReturnCapacity OwnRecords OwnAccount OwnBalance
variable {K P : Type} [DecidableEq K] [DecidableEq P]
variable (a : Account K P) (g : Terms K P) (cash : K) (t : Moment)

/-- Реконструкция для проверки суммы по § 24. Поле irregular хранит
договорную долю отдельного расхода, обычного покрытия здесь нет. -/
def projection (e : Entry K P) : GuaranteeCoverConsistency.Payment :=
  ⟨e.2.receipt.amount,0,permission a g t e.1,
    {irregular := (a.rulesAt g e.2.receipt.atTime).ownLiability}⟩

theorem limit (e : Entry K P) :
    CoverExposure.limit (projection a g t e) = allowed a g t e := by
  simp [CoverExposure.limit,CoverExposure.gross,CoverExposure.assessed,projection,
    Rules.performance,allowed,agreement,Share.amount]
  omega

def Applied (b : LiabilityBalance) :=
  let clock : Date := ⟨(),t,t,()⟩
  let d := b.allowed
  let r := b.refunded
  Witness PaymentConsistency.distribution (pay d clock (min r d)) (shares d r) ∧
  Witness PaymentDischargeConsistency.settlement (pay d clock r) (settled d r) ∧
  settled d r (.debt .first) = b.due ∧ settled d r .unapplied = excess b

theorem payment (b : LiabilityBalance) (eq : b.due = b.allowed - b.refunded) :
    Applied t b := by
  have clock : t.before t = false := by simp [Surety.Moment.before]
  refine ⟨dist _ _ _ clock,SettlementPaths.final _ _ _ clock,?_,?_⟩ <;>
    simp [settled,excess] <;> omega

variable (es : List (Entry K P)) (rs : List (Back K))

def Covered (e : Entry K P) :=
  skipRow g e = false →
  ∃ x, Witness CoverExposure.cover ⟨projection a g t e,e.2.receipt.atTime,t,()⟩ x ∧
    CoverExposure.gross x.1 = (line a g t rs e).allowed ∧
    x.2 + (line a g t rs e).allowed = e.2.receipt.amount

theorem covered (e : Entry K P) : Covered a g t rs e := by
  intro eligible
  obtain ⟨x,h⟩ := GuaranteeCoverConsistency.cover_realizable
    ⟨projection a g t e,e.2.receipt.atTime,t,()⟩ trivial
  have eq : x.1 = CoverExposure.assessed (projection a g t e) :=
    (GuaranteeCoverConsistency.split_iff _ _).mp h.1.1
  have l : CoverExposure.gross x.1 = (line a g t rs e).allowed := by
    rw [eq]
    simpa [line,eligible] using limit a g t e
  have sum : CoverExposure.gross x.1 + x.2 = e.2.receipt.amount := h.1.2
  exact ⟨x,h,l,by omega⟩

structure Report (b : LiabilityBalance) : Prop where
  verified : Verified a g cash t es rs
  result : b = total a g t rs es
  bounds : Bounds b
  refunds : b.refunded = sum (fun x => x.2.amount) rs
  conservation : b.due + b.refunded = b.allowed + surplus a g t es rs
  zero : b.due = 0 ↔ ∀ e ∈ es, (line a g t rs e).allowed ≤ (line a g t rs e).refunded
  rows : ∀ e ∈ es, Covered a g t rs e ∧ Applied t (line a g t rs e) ∧
    (line a g t rs e).refunded = back rs e.1

theorem report_iff (b : LiabilityBalance) :
    a.liability g cash t = .ok b ↔ ∃ xs ys, Report a g cash t xs ys b := by
  rw [exact_result]
  constructor
  · rintro ⟨xs,ys,v,rfl⟩
    obtain ⟨le,eq,z⟩ := balance a g t xs ys v.2.2.2
    exact ⟨xs,ys,v,rfl,le,all_back _ _ _ _ _ _ v,eq,z,fun e m =>
      ⟨covered a g t ys e,payment _ _ (row a g t ys e (v.2.2.2 e m)).2,
        allocated a g cash t xs ys v e m⟩⟩
  · rintro ⟨xs,ys,w⟩
    exact ⟨xs,ys,w.verified,w.result⟩

variable (f : File K P) (m : Recourse K P) (tr : RecoveryTrace K P)

theorem document (h : f.recoveryTrace m t true = .ok tr) :
    ∃ c xs ys, tr.state.initial.subject = .money c ∧
      Report m.cover tr.state.initial c t xs ys tr.liability := by
  obtain ⟨p,hp,rfl,_⟩ := (CapitalDecision.joint f m t true tr).mp h
  obtain ⟨c,eq,ok⟩ := (CapitalPreparation.preparedWith f m t true p hp).1
  obtain ⟨xs,ys,w⟩ := (report_iff m.cover p.state.initial c t p.liability).mp ok
  exact ⟨c,xs,ys,eq,w⟩

theorem separate (h : f.recoveryTrace m t false = .ok tr) : tr.liability = {} := by
  obtain ⟨p,hp,rfl,_⟩ := (CapitalDecision.joint f m t false tr).mp h
  obtain ⟨_,_,ok⟩ := (CapitalPreparation.preparedWith f m t false p hp).1
  exact (Except.ok.inj ok).symm

theorem combined (r : Recovery P K) (h : f.recovery m t = .ok r) :
    ∃ tr : RecoveryTrace K P, r = tr.result ∧
    ∃ c xs ys, tr.state.initial.subject = .money c ∧
      Report m.cover tr.state.initial c t xs ys r.ownLiability ∧
      (∃ ps, ReturnRegister.Legal r.outlays r.returns ps) ∧
      ∀ ps, ReturnRegister.Legal r.outlays r.returns ps →
        (∃ alloc, CapitalLedger.Common tr ps t alloc) ∧
        (r.onPrincipal = none ↔
          (∀ k, CapitalLedger.due tr ps t k = 0) ∧
          ∀ e ∈ xs, (line m.cover tr.state.initial t ys e).allowed ≤
            (line m.cover tr.state.initial t ys e).refunded) ∧
        CapitalClosing.remaining tr ps t + r.ownLiability.due + r.repaid + r.ownLiability.refunded =
          r.regular + r.byAgreement + r.bySeparatePermission + r.ownLiability.allowed +
            surplus m.cover tr.state.initial t xs ys := by
  obtain ⟨_,_,_,x,run,rfl,posts,legal,_⟩ := (CapitalTrace.joint f m t true r h)
  obtain ⟨c,xs,ys,eq,w⟩ := document t f m x run
  refine ⟨x,rfl,c,xs,ys,eq,w,⟨posts,legal⟩,?_⟩
  intro ps l
  refine ⟨CapitalLedger.assemble x ps t l,?_,?_⟩
  · rw [CapitalClosing.discharged f m t true x run ps l,w.zero]
  · have a := CapitalClosing.closing f m t true x run ps l
    have b : x.result.ownLiability.due + x.result.ownLiability.refunded =
        x.result.ownLiability.allowed + surplus m.cover x.state.initial t xs ys := w.conservation
    omega

end Obligations.Audit.OwnClosing
