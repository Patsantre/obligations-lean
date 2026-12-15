import Audit.BookClaimRevisedEvidence
namespace Obligations.Audit.BookClaimRevision
open BookClaimCausation BookClaimExposure
open BookClaimRevisedEvidence BookClaimRevisedArchive
open BookSameData (Expenses bill minorFile firstDay)
open BookEditionsTests (points)
open BookAnnex (cost)
open BookFilingFamily (Core)
set_option maxRecDepth 8192
set_option maxHeartbeats 5500000

variable (e : Expenses) (xs : List BookShareHistory.Row) (zs : List BookBeneficiary.Point)
variable (d : BookClaimPortions.Case) (closed : Bool) (n p u v : Nat)

def joint :=
  n ≤ 450 ∧ ∃ core : Core,
    audited e (add n p :: xs) zs d closed core ∧
    core.schedule (450-n) 420 = p ∧
    matchesAt e n core.schedule u v ∧
    shared minorFile core.schedule n e u v

def net :=
  ∃ i j, cost e.g e.x e.a = some i ∧ cost e.g e.y e.b = some j ∧
    u = 450-n-p+i ∧ v = p+j

theorem joint105 :
    joint e xs zs d closed n p u v ↔ possible e xs zs d closed n p ∧ net e n p u v := by
  constructor
  · rintro ⟨le,core,a,eq,ok,_⟩
    have legal := (BookClaimCause.state _ _ _ _ a.1).1
    have amounts := (BookClaimRevisedCosts.costs _ _ legal _ _ _).mp
      ((match_iff ..).mp ok)
    refine ⟨⟨le,core,a,eq,?_⟩,?_⟩
    · intro x
      have out := recompute _ legal n x
      simp only [distribution,eq,BookBeneficiary.assigned] at out
      exact out
    simp only [distribution,eq,BookBeneficiary.assigned] at amounts
    exact amounts
  rintro ⟨⟨le,core,a,eq,_⟩,amounts⟩
  have legal := (BookClaimCause.state _ _ _ _ a.1).1
  have ok : BookClaimRevisedCosts.accepted core.schedule n e u v := by
    rw [BookClaimRevisedCosts.costs _ _ legal]
    simp only [distribution,eq,BookBeneficiary.assigned]
    exact amounts
  exact ⟨le,core,a,eq,(match_iff ..).mpr ok,transfer _ _ _ _ _ _ firstDay legal ok⟩

theorem determined (m q : Nat) (a : joint e xs zs d closed n p u v)
    (b : joint e xs zs d closed m q u v) : n = m ∧ p = q := by
  obtain ⟨⟨le,core,t,eq,_⟩,i,j,c,k,s,r⟩ := (joint105 ..).mp a
  obtain ⟨⟨lm,other,t',eq',_⟩,i',j',c',k',s',r'⟩ := (joint105 ..).mp b
  have samen := Option.some.inj (c.symm.trans c')
  have samep := Option.some.inj (k.symm.trans k')
  have h := (BookShareHistory.limits _ _ (BookClaimCause.state _ _ _ _ t.1).1
    (450-n) 420 (by omega) (by decide)).1
  have g := (BookShareHistory.limits _ _ (BookClaimCause.state _ _ _ _ t'.1).1
    (450-m) 420 (by omega) (by decide)).1
  omega

theorem bill_iff :
    joint bill [] points paid true n p u v ↔
      n ≤ 450 ∧ low n ≤ p ∧ p ≤ high n ∧ u = 450-n-p+3 ∧ v = p+7 := by
  rw [joint105,interval]
  change (_ ∧ ∃ i j, some 3 = some i ∧ some 7 = some j ∧ u = 450-n-p+i ∧ v = p+j) ↔ _
  simp [and_assoc]

theorem infer :
    (∃ p, joint bill [] points paid true n p u v) ↔
      3 ≤ u ∧ 7 ≤ v ∧ n + u + v = 460 ∧ low n ≤ v-7 ∧ v-7 ≤ high n := by
  constructor
  · rintro ⟨p,h⟩
    obtain ⟨a,b,c,k,t⟩ := (bill_iff ..).mp h
    have upper : p ≤ 450-n := Nat.le_trans c (Nat.le_trans (Nat.min_le_left ..) (Nat.min_le_right ..))
    omega
  rintro ⟨a,b,c,k,t⟩
  refine ⟨v-7,(bill_iff ..).mpr ⟨by omega,k,t,by omega,by omega⟩⟩

theorem witness105 :
    joint bill [] points paid true 400 35 18 42 ∧
    joint bill [] points paid true 0 420 33 427 ∧
    (∀ n p, joint bill [] points paid true n p 18 42 → n = 400 ∧ p = 35) ∧
    BookFinding.actual (reports bill 400 ++ reports bill 0) BookBankGap.actual.cut =
      .error .conflictingEvidence := by
  have original := (bill_iff 400 35 18 42).mpr (by decide)
  exact ⟨original,(bill_iff ..).mpr (by decide),
    fun n p h => determined _ _ _ _ _ _ _ _ _ _ _ h original,
    (collision ..).mpr (by decide)⟩

def recover (u v : Nat) : Option (Nat × Nat) :=
  let n := 460-(u+v)
  if 3 ≤ u ∧ 7 ≤ v ∧ u+v ≤ 460 ∧ low n ≤ v-7 ∧ v-7 ≤ high n
  then some (n,v-7) else none

theorem recover_iff : recover u v = some (n,p) ↔ joint bill [] points paid true n p u v := by
  constructor
  · unfold recover
    dsimp only
    split
    · next h =>
      intro eq
      have he := Option.some.inj eq
      obtain ⟨rfl,rfl⟩ := Prod.mk.inj he
      exact (bill_iff ..).mpr ⟨by omega,h.2.2.2.1,h.2.2.2.2,by omega,by omega⟩
    intro bad; contradiction
  intro a
  obtain ⟨x,y,z,b,c⟩ := (infer n u v).mp ⟨p,a⟩
  have eq := ((bill_iff ..).mp a).2.2.2.2
  unfold recover
  dsimp only
  rw [show 460-(u+v) = n by omega,if_pos ⟨x,y,by omega,b,c⟩,show v-7 = p by omega]

end Obligations.Audit.BookClaimRevision
