import Audit.BookClaimHistoryCounter
namespace Obligations.Audit.BookClaimHistoryModel
open BookClaimSetoff (Timing basisDay)
open BookClaimSetoffCase (data link u balances)
open BookClaimMixedTests (r)
open BookClaimRationalOrder (Trial)
open BookClaimCessionTests (buyer)
open BookOverdue (day)
open BookPointLinks (Receipt)
open BookClaimOpening (Key source)
open AssignedSetoff (Reading)
set_option maxRecDepth 8192
set_option maxHeartbeats 8000000
open BookClaimBook BookClaimHistory
open Discharge
open Subsidiary (Portion)
open BookClaimHistoryRun BookClaimHistoryRows BookClaimHistoryRead BookClaimHistoryPosition
open Delay (Side)
open BookClaimHistoryCalc PortionPartitionConsistency

open BookClaimHistoryBalance BookClaimHistoryCounter
open BookClaimBookModel BookClaimBookDates Consistency

def checked (v : View) (o : Result) :=
  statement v.history.k v.history.z o.2.book ∧
  o.2.remaining reverseKey (day 20) = .ok v.history.k ∧
  o.2.remaining main (day 20) (.part ⟨0,30*v.history.k⟩) = .ok (value o .buyer) ∧
  o.2.remaining main (day 20) (.part ⟨30*v.history.k,290*v.history.k⟩) = .ok (value o .old) ∧
  o.2.remaining price (day 20) = .ok (value o .price)

theorem actual (v : View) (o : Result) (p : possible v o) : checked v o := by
  obtain ⟨a,b,h,_⟩ := p
  rw [strict] at h
  have pos : 0 < v.history.k := a ▸ o.1.pos
  obtain ⟨x,y,r,e⟩ := balances o.1
  have le : v.history.z ≤ 29*v.history.k := by omega
  have full := complete v.history.k v.history.z v.history.s v.history.law v.history.pact pos le
  have posted := Except.ok.inj h
  have app : o.2.applied "n" = 0 := by rw [← posted]; rfl
  have q : value o .buyer = 30*v.history.k-v.history.z := by
    simp only [value,app,r]
    omega
  have u : value o .old = 0 := x
  have w : value o .price = 0 := y
  unfold checked
  rw [q,u,w,← posted]
  exact ⟨full,counter _ _ v.history.s v.history.law v.history.pact pos le,full.2.2.2.2⟩

def audited : Model Input Unit Rule Claim Finding Result :=
  {BookClaimBookModel.model with possible := fun v o => possible v o ∧ checked v o}

theorem joint : JointlyRealizable audited := by
  intro v valid
  obtain ⟨o,p,all⟩ := BookClaimBookModel.joint v valid
  exact ⟨o,⟨p,actual v o p⟩,all⟩

theorem compatible : Compatible audited := joint_implies_compatible _ joint

theorem uniqueResult (v : View) (o r : Result) (a : audited.possible v o)
    (b : audited.possible v r) : o = r :=
  BookClaimBookModel.unique v o r a.1 b.1

theorem domain (i : Input) :
    (∃ o, audited.possible ⟨i,day 20,day 20,()⟩ o) ↔ 0 < i.k ∧ i.z ≤ i.k*29 := by
  rw [← exactDomain]
  exact ⟨fun ⟨o,h⟩ => ⟨o,h.1⟩,fun ⟨o,p⟩ => ⟨o,p,actual _ o p⟩⟩

end Obligations.Audit.BookClaimHistoryModel
