import Audit.BookAwardPlan
import Audit.BookAwardRoute
namespace Obligations.Audit.BookEarlySale
open Surety BookFill BookFill.ChargeTests
open PersonalLiquidationConsistency (Sequence)
set_option maxRecDepth 12288
set_option maxHeartbeats 8000000
variable (part objected intact yes : Bool) (seq : Sequence)
variable (e : Edit) (cash k : Nat)
local notation "D" => allocation e cash
local notation "A" => awardDue e cash k
local notation "J" => junior e cash

open Consistency Composition ClaimTransfer
def adviceOnly :=
  documented D ∧ timeline D ∧
  (∀ acct, TitleOK limited D provedIV endDate enteredIV acct →
    (noticeLedger D).atTime enteredIV.received = .ok acct) ∧
  (∀ extra : List (LinkReport String String), (∀ row ∈ extra, row.notified = false) →
    ∀ v, Witness AssignmentNoticeConsistency.model (letter limited provedIV) v ↔
      readNotice (noticeLedger D).proposal provedIV.delivered provedIV.elapsed (buyerNotice D) extra = .ok v)

theorem adviceOnly_iff : adviceOnly e cash ↔ J < 1000 := by
  constructor
  · exact fun h => (document_iff ..).mp h.1
  intro live
  have deal := (transfer e cash).mpr (readyToSell e cash live)
  exact ⟨(document_iff ..).mpr live,letterSchedule _,fun _ ok => (samePosting _).trans ok.posted,
    noticeWitness limited D provedIV 5 endDate enteredIV deal⟩

def creditLink (r : DebtPath String) :=
  r.opening = endDate ∧ r.id = continued.id ∧ r.debtor = continued.debtor ∧
  r.holder = continued.holder ∧ r.change = transferPlan ∧ r.estate = inheritedPlan ∧
  r.change.journal.all (fun y => y.id != enteredIV.receipt && y.id != examined.receipt) = true ∧
  (r.estate.payments ++ r.estate.other).all
    (fun y => y.id != enteredIV.receipt && y.id != examined.receipt) = true ∧
  awardData D k r.amount

theorem attachCredit (h : awardData D k A) (r : DebtPath String) (st : reconciled r A) :
    creditLink e cash k r := by
  obtain ⟨_,i,b,w,t,c,g,q,_⟩ := st
  refine ⟨t,i,b,w,c,g,?_,?_,q.symm ▸ h⟩
  · rw [c]; rfl
  rw [g]; rfl

def recalculate (d : Distribution) (k : Nat) :=
  (awardPosition d k).toOption.join.bind fun p => routeOf p.assigned

theorem recalculateEq {d : Distribution} {k n : Nat} (h : awardData d k n) :
    recalculate d k = routeOf n := by
  obtain ⟨p,hp,_,_,_,eq,_⟩ := h
  unfold recalculate
  rw [hp]
  change routeOf p.assigned = _
  rw [eq]

theorem creditChain (h : awardData D k A) (pos : 0 < A) :
    ∃ r, recalculate D k = some r ∧ reconciled r A ∧ creditLink e cash k r := by
  have bound := due_eq e cash k
  obtain ⟨r,run,st⟩ := readRoute A pos (routes500 _ pos (by omega))
  exact ⟨r,(recalculateEq h).trans run,st,attachCredit e cash k h r st⟩

def activeAward (r : DebtPath String) :=
  adviceOnly e cash ∧ PathOK r ∧ creditLink e cash k r ∧
  ∃ a acct, certifiedBefore r part objected intact yes seq e cash a acct

def updatedAward :=
  ∃ r, recalculate D k = some r ∧ activeAward part objected intact yes seq e cash k r

theorem buildActive (price : priced e) (live : J < 1000)
    (r : DebtPath String) (ok : PathOK r) (link : creditLink e cash k r) :
    activeAward part objected intact yes seq e cash k r := by
  obtain ⟨a,good⟩ := price
  obtain ⟨acct,v,doc⟩ := (document_iff ..).mpr live
  exact ⟨(adviceOnly_iff ..).mpr live,ok,link,a,acct,
    certifyBefore _ _ _ _ _ _ _ _ _ _ ok good (readyToSell e cash live) v doc⟩

theorem activeAmount (all : span allCredits 1 601) (ok : k ≤ 150) (r : DebtPath String)
    (out : activeAward part objected intact yes seq e cash k r) :
    priced e ∧ J < 1000 ∧ r.amount = A ∧ 0 < A := by
  obtain ⟨ad,hr,⟨_,_,_,_,_,_,_,_,data⟩,a,_,_,_,rep,_⟩ := out
  have live := (adviceOnly_iff ..).mp ad
  have eq := awardUnique data (awardPaid e cash k all ok live)
  exact ⟨⟨a,((replay ..).mp rep).1⟩,live,eq,eq ▸ hr.positive⟩

theorem fixedAward_iff (all : span allCredits 1 601) (ok : k ≤ 150) :
    activeAward part objected intact yes seq e cash k continued ↔ priced e ∧ A = 350 := by
  constructor
  · intro out
    obtain ⟨price,_,eq,_⟩ := activeAmount _ _ _ _ _ _ _ _ all ok _ out
    exact ⟨price,eq.symm⟩
  rintro ⟨price,eq⟩
  have form := due_eq e cash k
  have live : J < 1000 := by omega
  have h := awardPaid e cash k all ok live
  rw [eq] at h
  exact buildActive _ _ _ _ _ _ _ _ price live continued path_ok ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,h⟩

theorem updatedAward_iff (all : span allCredits 1 601) (ok : k ≤ 150) :
    updatedAward part objected intact yes seq e cash k ↔ priced e ∧ 0 < A := by
  constructor
  · rintro ⟨r,_,out⟩
    obtain ⟨price,_,_,pos⟩ := activeAmount _ _ _ _ _ _ _ _ all ok _ out
    exact ⟨price,pos⟩
  rintro ⟨price,pos⟩
  have form := due_eq e cash k
  have live : J < 1000 := by omega
  obtain ⟨r,run,st,link⟩ := creditChain e cash k (awardPaid e cash k all ok live) pos
  exact ⟨r,run,buildActive _ _ _ _ _ _ _ _ price live r st.1 link⟩

end Obligations.Audit.BookEarlySale
