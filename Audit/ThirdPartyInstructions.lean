import Audit.NoticeCoherence
import Audit.ThirdPartyTitleTests

namespace Obligations.Audit.ThirdPartyInstructions
open ClaimTransfer FormerCreditorPayment ThirdPartyTitle ThirdPartyClaims ThirdPartyFormer
open NoticeCoherence RecipientPayment PaymentAllocation ThirdPartyReceipt
variable {K P I : Type} {s : Sales K P I} {t : Tender s}
variable [DecidableEq K] [DecidableEq P]
variable (f : ThirdPartyReceipt.File t)

def instructions (ns : List (Notice K P)) (ps : List (TransferProof K P)) (time : Surety.Moment) :=
  let c : Series K P Unit := {base := notified f ns ps}
  c.possibleInstructions [⟨(funding f).proposal,.passed,amount f,0⟩] time

def permits (ns : List (Notice K P)) (ps : List (TransferProof K P)) (time : Surety.Moment) := do
  let xs ← instructions f ns ps time
  consistentNotice (xs.map (allowed s.seller))

private theorem conflict (rs : List NoticeResult)
    (none : ∀ b : Bool, ¬ ∀ n ∈ rs, permitsOld n = b) :
    ∃ x ∈ rs, ∃ y ∈ rs, permitsOld x = true ∧ permitsOld y = false := by
  have someValue (b : Bool) : ∃ n ∈ rs, permitsOld n = b := by
    apply Classical.byContradiction
    intro no
    apply none (!b)
    intro n hn
    have d : permitsOld n ≠ b := fun eq => no ⟨n,hn,eq⟩
    cases b <;> cases h : permitsOld n <;> simp_all
  obtain ⟨x,hx,u⟩ := someValue true
  obtain ⟨y,hy,v⟩ := someValue false
  exact ⟨x,hx,y,hy,u,v⟩

theorem transfer (positive : 0 < amount f) (parties : s.buyer ≠ s.seller)
    (ns : List (Notice K P)) (ps : List (TransferProof K P))
    (id : K) (time : Surety.Moment) (cash : Nat) (paid : cash ≠ 0)
    (after : time.before (effective f) = false)
    (reports : List NoticeResult)
    (read : noticeResults ns (funding f).proposal time ps = .ok reports) :
    let book := notified f ns ps
    let row : Entry K (Posting K P Unit) := ⟨(s.contract t.contract).id,id,time,
      .payAllocated ⟨s.buyer,s.seller,(),cash,false⟩ 0⟩
    ∃ a, (ledger f).atTime (effective f) = .ok a ∧
      ∀ rs, sent rs ≤ min (amount f) cash →
        ((book.post a row).bind (fun mid => remit book id mid rs)).map
          (fun last => (last.remaining,last.retained,last.receivedBy f.payment.payer)) =
        (permits f ns ps time).map fun b =>
          ((initial f).principal - (if b then min (amount f) cash else sent rs),
          (posted f).remaining.principal,sent rs) := by
  intro book row
  have diff : (funding f).proposal.move.toParty ≠ (funding f).proposal.move.fromParty :=
    f.payment.distinctFromCreditor
  have ne := (agrees _ _ _ _ _ read diff).1
  let c : Series K P Unit := {base := book}
  obtain ⟨xs,run,iff,_⟩ := consensus (funding f).proposal time reports c (amount f) read after rfl diff
  change instructions f ns ps time = .ok xs at run
  have eq : permits f ns ps time = consistentNotice (xs.map (allowed s.seller)) := by
    simp [permits,run,bind,Except.bind]
  rw [eq]
  cases decision : consistentNotice (xs.map (allowed s.seller)) with
  | ok b =>
    obtain ⟨a,result,_,_,_,_,_,post⟩ := ThirdPartyFormer.forwarded f positive parties ns ps
      id time cash paid reports b read ne ((iff b).mp decision)
    exact ⟨a,result,post⟩
  | error issue =>
    have none (b : Bool) (all : ∀ n ∈ reports, permitsOld n = b) : False := by
      have impossible : Except.error issue = Except.ok b := decision.symm.trans ((iff b).mpr all)
      contradiction
    obtain ⟨x,hx,y,hy,u,v⟩ := conflict reports none
    obtain ⟨a,result,fail⟩ := disputed f positive parties ns ps id time cash paid reports x y read hx hy u v
    have gap : issue = .noticeEvidence := by
      unfold consistentNotice at decision
      split at decision <;> cases decision
      rfl
    subst issue
    refine ⟨a,result,fun rs _ => ?_⟩
    change book.post a row = _ at fail
    rw [fail]
    rfl

theorem paragraph (Key Party : Type) :
    Paragraphs.Specializes (AssignmentNoticeConsistency.model (K := Key) (P := Party))
      (Paragraphs.entry ⟨.succession,3⟩).statement := by
  repeat first | exact .direct | apply Paragraphs.Specializes.typeArg | apply Paragraphs.Specializes.arg

namespace Tests
open ThirdPartyBookTests ThirdPartyTitleTests

def request : Notice Nat String :=
  {letter (.received ⟨12,0⟩) with sender := "плательщик",mayPayOldAgain := some ⟨13,2⟩}

def proof : TransferProof Nat String :=
  ⟨33,1,"продавец","плательщик","покупатель","продавец",.statutoryEvent,⟨13,3⟩,true⟩

theorem deadline :
    permits (file 11) [request] [proof] ⟨13,1⟩ = .ok false ∧
    permits (file 11) [request,request] [proof] ⟨13,2⟩ = .ok true ∧
    permits (file 11) [request] [proof] ⟨13,3⟩ = .ok false ∧
    permits (file 11) [request] [{proof with right := 2}] ⟨13,3⟩ = .ok true :=
  ⟨rfl,rfl,rfl,rfl⟩

theorem uncertainty :
    permits (file 11) [letter .unproved] [] ⟨13,1⟩ = .error .noticeEvidence ∧
    permits (file 11) [letter .unproved,letter (.received ⟨12,0⟩)] [] ⟨13,1⟩ = .ok false ∧
    permits (file 11) [{request with delivery := .unproved}] [] ⟨13,2⟩ = .ok true ∧
    permits (file 11) [{request with delivery := .unproved}] [proof] ⟨13,3⟩ = .error .noticeEvidence :=
  ⟨rfl,rfl,rfl,rfl⟩

end Tests
end Obligations.Audit.ThirdPartyInstructions
