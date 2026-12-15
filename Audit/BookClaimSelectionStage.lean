import Audit.BookClaimSelectionPack
namespace Obligations.Audit.BookClaimSelectionStage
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
open BookClaimHistoryCover
open Delay (Case Entry)
open Surety (Moment)
open BookClaimCredits BookClaimCreditsPosition
open BookClaimCreditsDates
open BookClaimCreditsEvents
open BookClaimCreditsRead
open BookClaimConcurrent
open BookClaimConcurrentRun
open BookClaimConcurrentBook
open BookClaimConcurrentCalendar
variable (k z w : Nat)
open BookClaimConcurrentEvents
open BookClaimConcurrentOrder
variable (s : Timing) (law pact : Option Bool)
open BookClaimConcurrentPayment
open BookClaimConcurrentJoint
open BookClaimConcurrentPost
open Setoff (Chunk Match)
open BookClaimSelection
open BookClaimSelectionOpen
open Setoff (portionUnits availableAmount postChunks packJournal packAvailable Stage Working)
open BookClaimSelectionPack

abbrev W := Working (ledger k z s law pact) (day 20)
def start : W k z s law pact := ⟨⟨day 20,ledger k z s law pact,[]⟩,.initial,rfl,rfl⟩
def entry : Match := ⟨"n",day 12,day 20,0,z,w,(main.contract,main.duty)⟩
def finish : W k z s law pact :=
  ⟨⟨day 20,combined k z w s law pact,[entry z w]⟩,
    .post .initial (entry z w) reverseKey main tag (day 20) rfl,rfl,rfl⟩

def stage (n : Setoff.Notice String) (allow : Option Bool) : Stage String :=
  ⟨n,allow,day 12,day 20,region k,region (30*k)⟩

theorem okBind {A B E : Type} (v : A) (f : A → Except E B) :
    (Except.ok v >>= f) = f v := rfl

theorem doneBind {A B E : Type} (v : A) (f : A → Except E B) :
    (pure v >>= f) = f v := rfl

def verify (out : W k z s law pact) : Except (Damages.Issue String) (W k z s law pact) := do
  for (key,p,prior) in [(reverseKey,region k,portionUnits [region k]),(main,region (30*k),portionUnits [free k z])] do
    let c ← out.book.history key (day 20) (day 20)
    let after ← c.position p (day 20) (day 20)
    if after.outstanding+w != prior then throw .chronology
  return out


theorem observed (l : Ledger) (key : Key) (d : D) (p : Portion) (ext : Extent) (n : Nat)
    (f : l.findDuty key = .ok d) (r : d.range ext = .ok p)
    (h : l.remaining key (day 20) (day 20) ext = .ok n) :
    ∃ c v, l.history key (day 20) (day 20) = .ok c ∧
      c.position p (day 20) (day 20) = .ok v ∧ v.outstanding = n := by
  simp only [Book.remaining,f,r,bind,Except.bind,pure,Except.pure] at h
  split at h
  · contradiction
  · rename_i c a
    split at h
    · contradiction
    · rename_i v b
      exact ⟨c,v,a,b,Except.ok.inj h⟩

theorem validated (pos : 0 < k) (le : z ≤ 29*k) (bound : w ≤ k) :
    verify k z w s law pact (finish k z w s law pact) = .ok (finish k z w s law pact) := by
  obtain ⟨_,_,_,m,_,_,r⟩ := joint k z w s law pact pos le bound
  let l := combined k z w s law pact
  have small : 30*k ≤ 290*k := by omega
  obtain ⟨a,x,h,i,j⟩ := observed l reverseKey (duty reverseKey k (basisDay s)) (region k) .whole _
    rfl (whole ..) r
  obtain ⟨p,y,q,u,v⟩ := observed l main (base k) (region (30*k)) (.part (region (30*k))) _
    rfl (range _ _ _ _ _ (Nat.zero_le _) small) m
  have h1 : (x.outstanding+w != portionUnits [region k]) = false := by
    simp [portionUnits,region,j]; omega
  have h2 : (y.outstanding+w != portionUnits [free k z]) = false := by
    simp [portionUnits,free,v]; omega
  have bk : (finish k z w s law pact).book = l := rfl
  simp only [verify,bk,List.forIn_cons,List.forIn_nil,h,i,q,u,h1,h2,Bool.false_eq_true,if_false,
    bind,Except.bind,pure,Except.pure]

def clearance (l : Ledger) (xs : List Row) : Except (Damages.Issue String) PUnit :=
  forIn xs PUnit.unit fun row _ => do
    let d ← l.findDuty row.target
    let _ ← d.range row.extent
    if l.records.any (fun old => old.target == row.target && old.id == tag) then throw (.conflictingEntry tag)
    return .yield PUnit.unit

theorem unusedTag (key : Key) :
    (rows k z).any (fun old => old.target == key && old.id == tag) = false := by
  simp only [rows,part]
  repeat' first | rfl | split
  all_goals simp (config := {decide := true}) [tag,r,u,BookPointLinks.sample]

theorem allowed (le : z ≤ 29*k) (bound : w ≤ k) :
    clearance (ledger k z s law pact) [active w,passive z w] = .ok ⟨⟩ := by
  let l := ledger k z s law pact
  have a : l.findDuty reverseKey = .ok (duty reverseKey k (basisDay s)) := rfl
  have b : l.findDuty main = .ok (base k) := rfl
  have x : (duty reverseKey k (basisDay s)).range (.part (leg 0 w)) = .ok (leg 0 w) :=
    range _ _ _ _ _ (Nat.zero_le _) (by omega)
  have y : (base k).range (.part (leg z w)) = .ok (leg z w) := range _ _ _ _ _ (by omega) (by omega)
  have e : l.records = rows k z := rfl
  change clearance l _ = _
  simp only [clearance,active,passive,offset,List.forIn_cons,List.forIn_nil,a,b,x,y,e,unusedTag,
    Bool.false_eq_true,if_false,bind,Except.bind,pure,Except.pure]

theorem via {A B E : Type} (c : Except E PUnit) (ok : c = .ok ⟨⟩) (x : A) (f : A → Except E B) :
    ((c >>= fun _ => pure x) >>= f) = f x := by rw [ok];rfl

end Obligations.Audit.BookClaimSelectionStage
