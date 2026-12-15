import Audit.TransferCommon

/-! Дата осведомлённости лица и дата установления этого факта различаются.
Временная модель описывает пополнение материалов без отзыва доказательств. -/
namespace Obligations.Audit.TransferKnowledge
open ClaimTransfer Priority TransferRisk
open Surety (Moment)
variable {P : Type} [DecidableEq P]

def evidence (h : TransferRisk.History P) (paid seen : Moment) (actor : P) :=
  ∃ k ∈ h.facts, k.right = h.right ∧ k.firstDeal = h.first.deal ∧
    k.actor = actor ∧ paid.before k.fromTime = false ∧ seen.before k.provedOn = false

def flag (r : Risk String P) (seller : Bool) :=
  if seller then r.assignorBears else r.recipientBears

def party (h : TransferRisk.History P) (seller : Bool) :=
  if seller then h.assignor else h.payment.recipient

theorem flag_iff (h : TransferRisk.History P) (paid seen : Moment) (r : Risk String P)
    (ok : assess h paid seen = .ok (some r)) (seller : Bool) :
    flag r seller = true ↔ evidence h paid seen (party h seller) := by
  obtain ⟨w,_⟩ := registered _ _ _ _ ok
  rw [model,ParagraphSources.Applications.witness_iff,Consistency.Family.witness_iff] at w
  have pos := (w.2 () trivial).1
  let relevant := fun k : Knowledge String P =>
    k.right == h.right && k.firstDeal == h.first.deal && !seen.before k.provedOn &&
    (k.actor == h.assignor || k.actor == h.payment.recipient)
  have e : flag r seller = true ↔
      ∃ k ∈ h.facts, relevant k = true ∧ k.actor = party h seller ∧ paid.before k.fromTime = false := by
    cases seller
    · exact pos.2.2.2.2
    exact pos.2.2.2.1
  rw [e]
  unfold evidence
  constructor
  · rintro ⟨k,m,g,a,t⟩
    simp [relevant] at g
    exact ⟨k,m,g.1.1.1,g.1.1.2,a,t,g.1.2⟩
  rintro ⟨k,m,right,deal,a,t,proof⟩
  refine ⟨k,m,?_,a,t⟩
  cases seller <;> simp [relevant,right,deal,proof,a,party]

def newProof (h : TransferRisk.History P) (paid before after : Moment) (actor : P) :=
  ∃ k ∈ h.facts, k.right = h.right ∧ k.firstDeal = h.first.deal ∧
    k.actor = actor ∧ paid.before k.fromTime = false ∧ before.before k.provedOn = true ∧
    after.before k.provedOn = false

theorem update (h : TransferRisk.History P) (paid a b : Moment) (x y : Risk String P)
    (ordered : b.before a = false)
    (old : assess h paid a = .ok (some x)) (now : assess h paid b = .ok (some y))
    (seller : Bool) :
    flag y seller = true ↔ flag x seller = true ∨ newProof h paid a b (party h seller) := by
  rw [flag_iff _ _ _ _ old,flag_iff _ _ _ _ now]
  constructor
  · rintro ⟨k,m,right,deal,who,time,seen⟩
    cases e : a.before k.provedOn with
    | false => exact .inl ⟨k,m,right,deal,who,time,e⟩
    | true => exact .inr ⟨k,m,right,deal,who,time,e,seen⟩
  rintro (⟨k,m,right,deal,who,time,seen⟩|⟨k,m,right,deal,who,time,_,seen⟩)
  · refine ⟨k,m,right,deal,who,time,?_⟩
    simp [Moment.before] at ordered seen ⊢
    omega
  exact ⟨k,m,right,deal,who,time,seen⟩

theorem unchanged (h : TransferRisk.History P) (paid a b : Moment) (x y : Risk String P)
    (ordered : b.before a = false)
    (old : assess h paid a = .ok (some x)) (now : assess h paid b = .ok (some y))
    (quiet : ∀ actor, ¬ newProof h paid a b actor) : x = y := by
  obtain ⟨_,f,p,n⟩ := registered _ _ _ _ old
  obtain ⟨_,g,q,m⟩ := registered _ _ _ _ now
  have eq (s : Bool) : flag y s = flag x s :=
    Bool.eq_iff_iff.mpr ((update _ _ _ _ _ _ ordered old now s).trans
      ⟨fun h => h.resolve_right (quiet _),Or.inl⟩)
  have l : y.assignorBears = x.assignorBears := eq true
  have r : y.recipientBears = x.recipientBears := eq false
  cases x; cases y
  simp_all only [Risk.mk.injEq,and_self]

end Obligations.Audit.TransferKnowledge
