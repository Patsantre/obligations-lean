import Audit.ThirdPartyClaims

namespace Obligations.Audit.ThirdPartyCalendar
open Consistency RecipientPayment ThirdPartyPayment PaymentAllocation ThirdPartyReceipt
open ThirdPartyClaims
variable {K P I Q R T : Type} {s : Sales K P I} {t : Tender s}
variable [DecidableEq K] [DecidableEq P]
variable (h : ThirdPartyClaims.History t Q R)

def atDay (d : Surety.Moment) : Assessment (ThirdPartyClaims.History t Q R) Unit :=
  ⟨{h with day := d.day},d,d,()⟩

def due := (initial h.toFile).principal
def ahead := PerformanceCostConsistency.earlier (initial h.toFile) (priority h.toFile) .principal

def taken (d : Surety.Moment) :=
  min (due h) (h.payment.file.handover.credited d.day - ahead h)

def right (d : Surety.Moment) :=
  match h.basis with
  | .independentUncompensatedInterest => taken h d
  | .agreedGift | .dischargesOwnDebt => 0

def Snapshot (d : Surety.Moment) (o : ThirdPartyClaims.Outcome P I) :=
  Composition.Witness ThirdPartyClaims.model (atDay h d) o

theorem amounts (d : Surety.Moment) (o : ThirdPartyClaims.Outcome P I) (w : Snapshot h d o) :
    o.money.received.credited = h.payment.file.handover.credited d.day ∧
    o.money.third.sellerPrincipal + taken h d = due h ∧
    o.money.third.acquiredPrincipal = right h d := by
  obtain ⟨⟨l,_,amt,_,_⟩,_⟩ := (Family.witness_iff ..).mp w
  let f := (atDay h d).history.toFile
  have eq : principalPaid f = taken h d := principal_exact f
  have balance : o.money.third.sellerPrincipal = (posted f).remaining.principal :=
    l.2.2.1.trans (congrArg PaymentComponents.Debt.principal l.2.1)
  refine ⟨l.1,?_,?_⟩
  · rw [balance,← eq]
    exact ThirdPartyPayment.principalSplit _ _ _
  · rw [amt]
    change ThirdPartyConsistency.acquired h.basis (initial f).principal
      (posted f).remaining.principal = right h d
    unfold right
    cases h.basis
    · rfl
    · rfl
    · exact eq

theorem ordered (d e : Surety.Moment) (le : d.day ≤ e.day)
    (x y : ThirdPartyClaims.Outcome P I) (u : Snapshot h d x) (v : Snapshot h e y) :
    y.money.third.sellerPrincipal ≤ x.money.third.sellerPrincipal ∧
    x.money.third.acquiredPrincipal ≤ y.money.third.acquiredPrincipal ∧
    (x.money.received.credited = y.money.received.credited →
      x.money.third.sellerPrincipal = y.money.third.sellerPrincipal ∧
      x.money.third.acquiredPrincipal = y.money.third.acquiredPrincipal) := by
  obtain ⟨a,b,c⟩ := amounts h d x u
  obtain ⟨p,q,r⟩ := amounts h e y v
  have mon := creditMonotone h.payment.file.handover d.day e.day le
  rw [a,p,c,r]
  have inc : taken h d ≤ taken h e := by
    unfold taken
    exact Nat.le_min.mpr ⟨Nat.min_le_left ..,Nat.le_trans (Nat.min_le_right ..) (Nat.sub_le_sub_right mon _)⟩
  have same (eq : h.payment.file.handover.credited d.day = h.payment.file.handover.credited e.day) :
      taken h d = taken h e := by simp only [taken,eq]
  refine ⟨by omega,?_,?_⟩
  · cases z : h.basis <;> simp [right,z,inc]
  · intro eq
    have k := same eq
    exact ⟨by omega,by simp [right,k]⟩

theorem all_dates (ds : T → Surety.Moment)
    (basis : h.payment.internalBasis = h.basis.internal)
    (offered : ∀ i, h.payment.file.handover.cash.day ≤ (ds i).day) :
    ∃ o : T → ThirdPartyClaims.Outcome P I, (∀ i, Snapshot h (ds i) (o i)) ∧
      ∀ i j, (ds i).day ≤ (ds j).day →
        (o j).money.third.sellerPrincipal ≤ (o i).money.third.sellerPrincipal ∧
        (o i).money.third.acquiredPrincipal ≤ (o j).money.third.acquiredPrincipal ∧
        ((o i).money.received.credited = (o j).money.received.credited →
          (o i).money.third.sellerPrincipal = (o j).money.third.sellerPrincipal ∧
          (o i).money.third.acquiredPrincipal = (o j).money.third.acquiredPrincipal) := by
  have each (i) : ∃ o, Snapshot h (ds i) o := by
    have self : (ds i).before (ds i) = false := by simp [Surety.Moment.before]
    exact ThirdPartyClaims.jointly_realizable _ ⟨⟨self,rfl,basis⟩,offered i⟩
  exact ⟨fun i => (each i).choose,fun i => (each i).choose_spec,fun i j le =>
    ordered h _ _ le _ _ (each i).choose_spec (each j).choose_spec⟩

end Obligations.Audit.ThirdPartyCalendar
