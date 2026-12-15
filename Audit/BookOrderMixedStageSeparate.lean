import Audit.BookOrderMixedStageLift
import Audit.BookOrderMixedStageModel
namespace Obligations.Audit.BookFill.Sales.Timed.OrderAudit.Timeline.Mixed
open Consistency Composition BookReadings BookChronology Identity Events Surety Origin
variable {P I J : Type} [DecidableEq P]
set_option maxRecDepth 8192
set_option maxHeartbeats 850000
namespace Proceedings
open Setoff SetoffOrderAgreement

variable {C V E : Type} (cs : List C) (view : Setoff.Result P → C → Except E V)
variable (b : Discharge.Book String P) (ns : List (Setoff.Notice P)) (seen : Moment)

def stable :=
  ∃ xs, noticeStages b ns seen = .ok xs ∧
    ∃ out, ∀ ys, StageOrder (byDecision xs) ys → agrees cs view out (replay b ns seen ys)

variable {a : Archive P} {rows : List (Notice String)}
variable (ds : I → Draft a rows) (policy : Policy P) (vs : I → Input P)
  (edge : I → I → Bool)
def independent (e : Empty) : Constraint := nomatch e
local notation "F" => fits ds policy vs edge independent
local notation "K" => keyOf vs (reference ∘ vs)

theorem attach (ready : complete105 ds policy vs (reference ∘ vs) edge)
    {xs ys : Stages P} (read : noticeStages b ns seen = .ok xs) (ord : StageOrder (byDecision xs) ys) :
    ∃ r, F r ∧ trace b ns seen r ys := by
  obtain ⟨f,ok,c,w⟩ := ready
  obtain ⟨time,eq⟩ := projection f c ys
  have good : explains ds K (restrict (merge f ys)) := by rw [eq]; exact ok
  refine ⟨merge f ys,⟨good,time,(fun e => nomatch e),?_⟩,realizeOrder b ns seen read ord f c⟩
  rw [Fixed.shared105,computed]
  rw [Fixed.shared105,computed] at w
  exact w

theorem separate105 :
    JointlyRealizable (model cs view b ns seen ds policy vs edge independent) ↔
      complete105 ds policy vs (reference ∘ vs) edge ∧ stable cs view b ns seen := by
  rw [joint_exact]
  constructor
  · rintro ⟨r,⟨ok,c,_,w⟩,out,cert,all⟩
    have old : complete105 ds policy vs (reference ∘ vs) edge := ⟨_,ok,suborder c,w⟩
    obtain ⟨_,⟨xs,read,_⟩,_⟩ := cert.stages
    refine ⟨old,xs,read,out,?_⟩
    intro ys ord
    obtain ⟨u,fit,t⟩ := attach b ns seen ds policy vs edge old read ord
    exact all u fit _ (.inr ⟨ys,t,rfl⟩)
  rintro ⟨old,xs,read,out,all⟩
  obtain ⟨r,fit,t⟩ := attach b ns seen ds policy vs edge old read (original_order _)
  obtain ⟨first,eq,matchFirst⟩ := all _ (original_order _)
  refine ⟨r,fit,first,(certified ..).mp (.inr ⟨_,t,eq⟩),?_⟩
  rintro u _ y (⟨err,h,_⟩|⟨ys,⟨zs,h,ord,_⟩,rfl⟩) <;> rw [read] at h <;> cases h
  obtain ⟨z,run,same⟩ := all ys ord
  refine ⟨z,run,?_⟩
  intro k m
  obtain ⟨v,a,before⟩ := matchFirst k m
  obtain ⟨w,d,after⟩ := same k m
  cases Except.ok.inj (a.symm.trans d)
  exact ⟨_,before,after⟩

end Proceedings

end Obligations.Audit.BookFill.Sales.Timed.OrderAudit.Timeline.Mixed
