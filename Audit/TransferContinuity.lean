import Audit.TransferRevision

namespace Obligations.Audit.TransferContinuity
open ClaimTransfer Priority FormationTransfer TransferPriority
open TransferCommon (History Outcome)
open TransferAsOf (qualifies splitFor)
open TransferDelta (Wire)
open Surety (Moment)
open Consistency Composition
variable {P : Type} [DecidableEq P]

theorem sameDay (h : History P) (t : Moment) (o : Outcome P)
    (base : Formation.established h.contest.bundle.link.origin t t)
    (lookup : ∃ ws, raw h.contest t = .ok ws ∧
      ws.find? (fun w => w.id == h.row.id) = some h.row)
    (adm : TransferCommon.valid ⟨h,t,t,()⟩)
    (w : Witness (TransferCommon.model P) ⟨h,t,t,()⟩ o) :
    Witness (TransferAsOf.model P) ⟨h,t,t,()⟩ o := by
  let c := h.contest
  let l := c.bundle.link
  obtain ⟨_,time,mem,ins,yes,_,src,test,_⟩ := adm
  have whenPaid : h.row.time = t := time
  have ord := TransferCommon.orderOf c h.row t h.input whenPaid src
  have prior : TransferCommon.connected ⟨h,t,t,()⟩ o := w.1.1
  obtain ⟨rx,calcZ,_,_,_,_,_,reply⟩ := prior
  have agreed := (FormationTransfer.exact l.origin l.terms t h.due o.split
    ((ready_iff ..).mp yes)).mp calcZ
  obtain ⟨s,get,order,e,res⟩ := (TransferPriority.inspect_iff c t).mp ins
  have same := Option.some.inj (get.symm.trans agreed.1)
  subst s
  have eq := Except.ok.inj (e.symm.trans ord)
  subst order
  obtain ⟨lead,_,p,_,_,pos,matchP⟩ := res
  have copy := matchP
  obtain ⟨_,_,passed,holder,retained,_,stamp,_,_,_,stage,flag,_,original,_,share,used,_⟩ := copy
  have eqSplit : o.split = splitFor p h.input.first := by
    cases o with
    | mk z x a =>
      cases z
      simp only [splitFor,Split.mk.injEq]
      exact ⟨stage.symm,holder,share.symm,retained.trans original.symm,used.symm,passed.trans flag.symm⟩
  have amount := agreed.2.1
  have total : h.due + o.split.discharged = h.contest.bundle.link.origin.principal := agreed.2.2.1
  have getStage := agreed.2.2.2.2 l.terms.exercise
  have proof : TransferRisk.assess h.input t t = .ok (some o.risk) := by
    rcases (validate_iff c h.row t).mp test with absent|⟨y,i,result,source,ok,_⟩
    · have impossible := Except.ok.inj (absent.symm.trans rx)
      contradiction
    have same := Option.some.inj (Except.ok.inj (result.symm.trans rx))
    have sameInput := Option.some.inj (source.symm.trans src)
    subst y i
    rw [whenPaid] at ok
    exact ok
  have real : TransferAsOf.risk c h.row t t = .ok (some o.risk) := by
    obtain ⟨ws,readRows,found⟩ := lookup
    unfold TransferAsOf.risk
    change raw c t = .ok ws at readRows
    simp only [readRows,found,if_true]
    exact rx
  have ok : qualifies h t t p o.risk := by
    refine ⟨by simp [Moment.before],time,mem,(Formation.exact ..).mpr base,yes,src,lead,pos,?_,
      by omega,by omega,?_,real,proof⟩
    · rw [← eqSplit]; exact matchP
    rw [stage]
    exact getStage
  have built := TransferAsOf.assemble _ _ _ _ _ ok
  have eqAnswer : o.answer = TransferAsOf.answer h := by
    funext q
    apply propext
    rw [reply,holder]
    rfl
  have outEq : o = ⟨splitFor p h.input.first,o.risk,TransferAsOf.answer h⟩ := by
    cases o
    exact (Outcome.mk.injEq ..).mpr ⟨eqSplit,rfl,eqAnswer⟩
  rw [outEq]
  exact built

open CreditMoneyCatalog CreditMoneyLife
open CreditMoneyRegistry (Reading)

theorem fromLedger (os : FormationCheck.Sources P) (s : Reading) (xs : List (Slice P))
    (cs : List (Contest P)) (ok : TransferPriority.check os s xs cs = true)
    (c : Contest P) (mc : c ∈ cs) :
    ∃ (out : CreditMoneyLifeSeries.Results xs), ∃ m : c.bundle.link.origin.target ∈ keys xs,
      (∀ d, FormationCase.consistent os s xs d out (FormationCase.answer d)) ∧
      ∀ v r, State.live v r ∈ out ⟨c.bundle.link.origin.target,m⟩ →
        ∀ ws, raw c v.frame.time = .ok ws →
        ∀ w ∈ ws, w.time = v.frame.time → ws.find? (fun row => row.id == w.id) = some w →
        ∀ x, report c w v.frame.time = .ok (some x) →
        ∀ facts event, ∃ input o,
          let a : Assessment (History P) Unit :=
            ⟨⟨c,w,input,(r ()).due,facts,event⟩,v.frame.time,v.frame.time,()⟩
          Witness (TransferCommon.model P) a o ∧ Witness (TransferAsOf.model P) a o ∧
          TransferArchive.read ⟨c,w,facts,event⟩ v.frame.time = .ok o ∧
          o.risk = x ∧ o.split.share = (r ()).due := by
  obtain ⟨out,m,all,casesAt⟩ := TransferCommon.fromHistory os s xs cs ok c mc
  obtain ⟨_,other,_,unique,each⟩ := (TransferPriority.joint ..).mp ok
  have eq := unique _ _ _ (all (fun _ _ => ⟨⟨False,False,False⟩,none⟩))
  subst other
  obtain ⟨_,⟨_,_,linked⟩,_⟩ := each c mc
  refine ⟨out,m,all,?_⟩
  intro v r live ws readRows w mem time find x rep facts event
  obtain ⟨input,o,valid,proof,risk,_⟩ := casesAt v r live ws readRows w mem time x rep facts event
  let h : History P := ⟨c,w,input,(r ()).due,facts,event⟩
  have now := sameDay h v.frame.time o (linked _ _ live).1 ⟨ws,readRows,find⟩ valid proof
  have same : TransferArchive.read ⟨c,w,facts,event⟩ v.frame.time = .ok o := by
    apply (TransferArchive.read_iff ..).mpr
    refine ⟨h,rfl,?_⟩
    change Witness (TransferAsOf.model P) ⟨h,w.time,v.frame.time,()⟩ o
    rw [time]
    exact now
  have agreed : TransferCommon.connected ⟨h,v.frame.time,v.frame.time,()⟩ o := proof.1.1
  exact ⟨input,o,proof,now,same,risk,agreed.2.2.2.2.2.1⟩

end Obligations.Audit.TransferContinuity
