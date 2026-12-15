import Audit.FundedJoint

namespace Obligations.Audit.FundedSearch
open ClaimTransfer Bargain Consistency RecipientPayment ThirdPartyPayment PaymentAllocation
open FundedSeries ThirdPartyCalendar NoticeCalendar NoticeScenarios NoticeCopies NoticeDiagnosis
open FundedApplications
open ReceiptCalendar (Demand request)
open Surety (Moment)
variable {D K P I Q R : Type} {s : Sales K P I} {t : Tender s}
variable [DecidableEq D] [DecidableEq K] [DecidableEq P]
variable (h : ThirdPartyClaims.History t Q R) (r : Register D K P)
variable (ev : List (Attribution K P)) (qs : List (Observation P)) (ds : List Demand)

abbrev Dates := {d // d ∈ ds}
def cut (j : Dates ds) := j.val.cut

def Covered := (∀ d ∈ ds, ∃ q ∈ qs, q.cut = d.cut) ∧ (∀ q ∈ qs, ∃ d ∈ ds, d.cut = q.cut)

def answer (o : Result h r (Dates ds)) :=
  ∀ j, (∀ q ∈ qs, q.cut = cut ds j → compareResult q.question (o.views j).notice = .determined true) ∧
    SharedReceipts.total (book h r).series.base.collectionRule o.assigned
      (PairTurnover.slice (book h r).series.base (o.views j).state).atOld = j.val.amount

def Confirmed :=
  ∃ a o, (model h r ev (cut ds)).admissible a ∧
    Composition.Witness (model h r ev (cut ds)) a o ∧ answer h r qs ds o

theorem sound (covers : Covered qs ds) (yes : FundedCalendar.test h r ev qs ds = some true) :
    Confirmed h r ev qs ds := by
  let b := book h r
  obtain ⟨ok,clean,o,z,xs,v,w,_,_,init,complete,notices,later⟩ :=
    (FundedCalendar.exact h r ev qs ds (SaleAct I)).mp yes
  let a : Assessment (Input K P) Unit := ⟨xs,r.through,r.through,()⟩
  have checks (j : Dates ds) := (FundedCalendar.later_iff h r ev (SaleAct I) o z ok w init xs v j.val).mp
    (later _ j.property)
  have legal : domain h r ev (cut ds) a := by
    refine ⟨rfl,rfl,ok,clean,complete,?_⟩
    intro j
    obtain ⟨q,m,e⟩ := covers.1 _ j.property
    obtain ⟨begins,_,last,out,run,cert,_⟩ := checks j
    refine ⟨begins,?_,last,out,run,(PairTurnover.exact ..).mpr cert⟩
    change NoticeJudgment.model.admissible (atDate b xs j.val.cut)
    rw [← e]
    exact (notices q m).1
  have support : FundedJoint.Supports h r ev (cut ds) a v := by
    intro j state read
    obtain ⟨_,_,last,out,run,_,hit⟩ := checks j
    have e : state = last := Except.ok.inj (read.symm.trans run)
    subst state
    simp only [request,Option.some.injEq,Bool.and_eq_true,SharedReceipts.valid_iff] at hit
    exact hit.1
  obtain ⟨result,cert,assigned⟩ :=
    (FundedJoint.assignments h r ev (cut ds) a legal v).mpr support
  refine ⟨a,result,admissible h r ev _ a legal,cert,?_⟩
  obtain ⟨⟨_,_,views⟩,_⟩ := (ParagraphSources.Applications.dated_iff ..).mp cert
  intro j
  constructor
  · intro q m time
    obtain ⟨legitimate,other,proof,agrees⟩ := notices q m
    have eq : atDate b xs (probe (K := K) q).cut = atDate b a.history (cut ds j) := by
      change atDate b xs q.cut = atDate b xs _
      rw [time]
    rw [eq] at legitimate proof
    have same := Except.ok.inj ((deterministic _ _ legitimate proof).symm.trans
      (deterministic _ _ legitimate (views j).1))
    subst other
    exact of_decide_eq_true agrees
  · obtain ⟨_,_,last,out,run,_,hit⟩ := checks j
    have e : (result.views j).state = last := Except.ok.inj ((views j).2.1.symm.trans run)
    rw [assigned,e]
    simp only [request,Option.some.injEq,Bool.and_eq_true,decide_eq_true_eq] at hit
    exact hit.2

theorem complete (covers : Covered qs ds) (confirmed : Confirmed h r ev qs ds) :
    FundedCalendar.test h r ev qs ds = some true := by
  obtain ⟨a,o,adm,w,ans⟩ := confirmed
  obtain ⟨_,_,ready,clean,hist,all⟩ := adm.1
  obtain ⟨⟨snap,init,views⟩,_⟩ := (ParagraphSources.Applications.dated_iff ..).mp w
  refine (FundedCalendar.exact h r ev qs ds (SaleAct I)).mpr
    ⟨ready,clean,o.payment,o.initial,a.history,o.assigned,snap,?_,?_,init,hist,?_,?_⟩
  · exact (opening h r _ ready snap).1
  · exact (opening h r _ ready snap).2
  · intro q m
    obtain ⟨d,hd,time⟩ := covers.2 q m
    let j : Dates ds := ⟨d,hd⟩
    have eq : (probe (K := K) q).cut = cut ds j := time.symm
    unfold Fits
    rw [eq]
    exact ⟨(all j).2.1,(o.views j).notice,(views j).1,decide_eq_true ((ans j).1 q m time.symm)⟩
  · intro d hd
    let j : Dates ds := ⟨d,hd⟩
    have step := views j
    refine (FundedCalendar.later_iff h r ev (SaleAct I) o.payment o.initial ready snap init a.history o.assigned d).mpr
      ⟨(all j).1,(all j).2.1.1,(o.views j).state,(o.views j).sums,step.2.1,
        (PairTurnover.exact ..).mp step.2.2.1,?_⟩
    simp only [request,Option.some.injEq,Bool.and_eq_true,SharedReceipts.valid_iff,decide_eq_true_eq]
    exact ⟨step.2.2.2.1,(ans j).2⟩

theorem exact (covers : Covered qs ds) :
    FundedCalendar.test h r ev qs ds = some true ↔ Confirmed h r ev qs ds :=
  ⟨sound h r ev qs ds covers,complete h r ev qs ds covers⟩

end Obligations.Audit.FundedSearch
