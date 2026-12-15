import Audit.BookClaimFrameOriginal
namespace Obligations.Audit.BookClaimFrameJoint
open BookClaimFramePair BookClaimFrameOriginal BookClaimFrame
open BookSameData (Expenses bill minorFile)
open BookEditionsTests (points)
open BookClaimExposure (paid audited)
open BookClaimRevisedEvidence (matchesAt match_iff)
open BookClaimRevision (joint recover)
open BookAfterCut (payments9 early)
open BookFilingFamily (Core)
set_option maxHeartbeats 6500000
set_option maxRecDepth 8192

def paired (a b : Version) :=
  (∃ o, native minorFile a.schedule a.costs a.bank a.principal o) ∧
  ∀ o, native minorFile a.schedule a.costs a.bank a.principal o →
    a.has o ∧ ∃ p, b.has p ∧ sameOutside o p ∧ together a b o p ∧ sameChoices a b o p ∧
      a.write p = o ∧ (p = o ↔ b.amount = 400) ∧
      ∀ q, b.has q → sameOutside o q → q = p

variable (e : Expenses) (xs : List BookShareHistory.Row) (zs : List BookBeneficiary.Point)
variable (d : BookClaimPortions.Case) (closed : Bool) (n p u v : Nat)

def linked :=
  ∃ (core : Core) (a b : Version),
    audited e (BookClaimCausation.add n p :: xs) zs d closed core ∧
    core.schedule (450-n) 420 = p ∧ matchesAt e n core.schedule u v ∧
    a.schedule = core.schedule ∧ a.amount = 400 ∧ a.costs = e ∧
    a.bank = core.guarantor ∧ a.principal = core.principal ∧
    b.schedule = core.schedule ∧ b.amount = n ∧ b.costs = e ∧
    b.bank = u ∧ b.principal = v ∧ paired a b

theorem joint105 :
    linked e xs zs d closed n p u v ↔ joint e xs zs d closed n p u v := by
  constructor
  · rintro ⟨core,a,b,hit,eq,ok,_,_,_,_,_,fs,bn,be,bu,bv,⟨o,h⟩,all⟩
    obtain ⟨_,y,hy,_⟩ := all o h
    unfold Version.has at hy
    rw [fs,bn,be,bu,bv] at hy
    exact ⟨bn ▸ b.bounded,core,hit,eq,ok,y,hy⟩
  rintro ⟨le,core,hit,eq,ok,_⟩
  have valid := (BookClaimCause.state _ _ _ _ hit.1).1
  obtain ⟨seed,source⟩ := hit.1.2
  have original : native minorFile core.schedule e core.guarantor core.principal seed := source
  let a : Version := ⟨core.schedule,400,e,core.guarantor,core.principal,by decide,valid,
    amounts _ _ _ _ _ valid seed original payments9 early⟩
  let b : Version := ⟨core.schedule,n,e,u,v,le,valid,(match_iff ..).mp ok⟩
  refine ⟨core,a,b,hit,eq,ok,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,⟨seed,original⟩,?_⟩
  intro o old
  have h : a.has o := keep _ _ _ _ _ valid o old payments9 early
  refine ⟨h,b.write o,replace a b o h,costsOnly a b o h,allViews a b o h,align a b o h,undo a b o h,?_,
    fun q hq off => (BookClaimFramePair.unique a b o q h hq off).1⟩
  rw [identical a b o h]
  change (400 = n ∧ core.schedule (450-400) 420 = core.schedule (450-n) 420) ↔ n = 400
  exact ⟨fun k => k.1.symm,fun k => ⟨k.symm,by rw [k]⟩⟩

theorem recover_iff :
    recover u v = some (n,p) ↔ linked bill [] points paid true n p u v :=
  (BookClaimRevision.recover_iff ..).trans (joint105 ..).symm

theorem witness105 :
    linked bill [] points paid true 400 35 18 42 ∧
    linked bill [] points paid true 0 420 33 427 ∧
    ¬ linked bill [] points paid true 0 420 18 42 ∧
    ∀ n p, linked bill [] points paid true n p 18 42 → n = 400 ∧ p = 35 := by
  refine ⟨(recover_iff ..).mp rfl,(recover_iff ..).mp rfl,?_,?_⟩
  · rw [←recover_iff]; decide
  intro n p yes
  have eq := (recover_iff ..).mpr yes
  exact Prod.mk.inj (Option.some.inj (eq.symm.trans (show recover 18 42 = some (400,35) by rfl)))

end Obligations.Audit.BookClaimFrameJoint
