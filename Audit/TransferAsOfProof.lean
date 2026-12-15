import Audit.TransferAsOf

namespace Obligations.Audit.TransferAsOf
open ClaimTransfer Priority FormationTransfer TransferPriority
open TransferCommon (History Outcome)
open Surety (Moment)
open Consistency Composition
variable {P : Type} [DecidableEq P]

theorem future (c : Contest P) (cut seen : Moment) (s : Future.Stage)
    (time : seen.before cut = false)
    (ok : ready c.bundle.link.origin c.bundle.link.terms seen = true)
    (get : stage c cut seen = .ok s) :
    Witness (FormationTransfer.localModel P)
      ⟨source c.bundle.link.origin c.bundle.link.terms,cut,seen,()⟩ s := by
  let l := c.bundle.link
  obtain ⟨_,rest⟩ := (ready_iff ..).mp ok
  have validAt : (FormationTransfer.localModel P).admissible
      ⟨source l.origin l.terms,cut,seen,()⟩ := ⟨time,rest⟩
  obtain ⟨v,w⟩ := FutureAssignmentConsistency.future_realizable _ validAt
  have eq : stage c cut seen = .ok v :=
    w.2 l.terms.exercise () (.recorded _) rfl
  have one := Except.ok.inj (get.symm.trans eq)
  subst s
  exact w

theorem personal (h : History P) (cut seen : Moment) (nz : h.due ≠ 0) :
    Witness (PersonalDefenceConsistency.model P Nat)
      ⟨TransferCommon.claim h,cut,seen,()⟩
      (FormationClaims.accepts (TransferCommon.key h h.input.first.recipient) h.due
        ⟨h.facts,some h.event⟩) := by
  have q := FormationClaims.registered (TransferCommon.key h h.input.first.recipient)
    h.due nz h.facts h.event cut
  rw [FormationClaims.model,ParagraphSources.Applications.witness_iff,Family.witness_iff] at q
  exact q.2 true trivial

def answer (h : History P) := FormationClaims.accepts
  (TransferCommon.key h h.input.first.recipient) h.due ⟨h.facts,some h.event⟩

theorem assemble (h : History P) (cut seen : Moment) (p : Standing P) (x : Risk String P)
    (ok : qualifies h cut seen p x) :
    Witness (model P) ⟨h,cut,seen,()⟩ ⟨splitFor p h.input.first,x,answer h⟩ := by
  have original := ok
  obtain ⟨time,_,_,_,good,_,_,_,_,due,_,st,_,get⟩ := ok
  obtain ⟨w,first,_⟩ := TransferRisk.registered _ _ _ _ get
  rw [TransferRisk.model,ParagraphSources.Applications.witness_iff,Family.witness_iff] at w
  rw [model,ParagraphSources.Applications.witness_iff,Family.witness_iff]
  constructor
  · exact ⟨p,original,rfl,congrArg Grant.recipient first.symm,due,fun _ => Iff.rfl⟩
  intro i active
  cases i with
  | future => exact future _ _ _ _ time good st
  | risk => exact w.2 () trivial
  | notion | personal => exact personal _ _ _ active

theorem joint (P : Type) [DecidableEq P] : JointlyRealizable (model P) := by
  rintro ⟨h,cut,seen,⟨⟩⟩ ⟨p,x,ok⟩
  exact ⟨_,assemble h cut seen p x ok⟩

theorem unique (a : Assessment (History P) Unit) (x y : Outcome P)
    (u : connected a x) (v : connected a y) : x = y := by
  obtain ⟨p,⟨_,_,_,_,_,_,_,left,_,_,_,_,old,_⟩,s,_,_,f⟩ := u
  obtain ⟨q,⟨_,_,_,_,_,_,_,right,_,_,_,_,now,_⟩,z,_,_,g⟩ := v
  have pos := Option.some.inj (Except.ok.inj (left.symm.trans right))
  subst q
  have split := s.trans z.symm
  have r := Option.some.inj (Except.ok.inj (old.symm.trans now))
  have eq : x.answer = y.answer := by
    funext request
    apply propext
    rw [f,g,split]
  cases x; cases y
  simp_all only [Outcome.mk.injEq,and_self]

theorem exact (h : History P) (cut seen : Moment) :
    test h cut seen = true ↔
      ∃ o, Witness (model P) ⟨h,cut,seen,()⟩ o ∧
        ∀ y, Witness (model P) ⟨h,cut,seen,()⟩ y → y = o := by
  rw [test_iff]
  constructor
  · rintro ⟨p,x,ok⟩
    have w := assemble h cut seen p x ok
    exact ⟨_,w,fun y g => unique _ _ _ g.1.1 w.1.1⟩
  rintro ⟨o,w,_⟩
  obtain ⟨p,f,_⟩ := w.1.1
  exact ⟨p,o.risk,f⟩

end Obligations.Audit.TransferAsOf
