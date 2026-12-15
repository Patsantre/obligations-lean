import Audit.BatchAfterArchive
import Audit.BatchAssignedTests

namespace Obligations.Audit.BatchAfterTests
open Consistency Composition BatchAssigned BatchAfterBook BatchPayments BatchHandoverTests
open BatchRepaymentTests (source ids)
open BatchAssignedTests (request check checkedOutput sameHistory beforeCash separate data)
open BatchSettlementTests (input)
open BatchTimelineTests (answer fresh)
open BatchTimingTests (standard)
open BatchLiabilityTests (seen)
open BatchFieldTests (one)
open WireConsistency (Reading)
set_option maxHeartbeats 3000000
set_option maxRecDepth 8192

def limited (notified : Bool) (cap : Option Nat) :=
  let q := request 8 notified
  {q with notice := {q.notice with limit := cap}}

def book (q : Request String) (z : AssignedSetoff.Result String) (d : Nat) :=
  BatchAfterSetoff.ledger plan docs source ids "наличные" q [answer,result] z d

def figures (zs : List Closing) :=
  (sum Closing.paid zs,sum Closing.setoff zs,sum Closing.left zs,
    sum Closing.excess zs,sum Closing.done zs)

def exampleAt (q : Request String) (m : Reading) (n b paid excess : Nat) :=
  ∃ x z, BatchAssignedBook.result plan docs source ids "наличные" cash q m
    input [answer,result] x z standard seen fresh one ∧
    (∀ d, 8 ≤ d → BatchAfterSetoff.final plan docs source ids "наличные" cash q
      input [answer,result] x z d) ∧
    z.applied = n ∧ z.holderRemaining = b ∧
    figures (book q z 8) = (paid,n,0,excess,1350) ∧
    (∀ d, 8 ≤ d → sum Closing.left (book q z d) = 0 ∧ sum Closing.paid (book q z d) = paid)

theorem runCase (notified : Bool) (cap : Option Nat) (m : Reading) (n b paid excess : Nat)
    (value : check (limited notified cap) m = .ok (some (250,350,n,b)))
    (numbers : figures ((BatchAfterSetoff.raw plan docs source ids [answer,result] 8).map
      (adjust "наличные" n)) = (paid,n,0,excess,1350)) :
    exampleAt (limited notified cap) m n b paid excess := by
  let q := limited notified cap
  obtain ⟨z,run,_,_,used,left⟩ := checkedOutput q m n b value
  obtain ⟨x,_,v⟩ := sameHistory m
  have good : scope plan docs source ids "наличные" cash q m input := by
    refine ⟨⟨["банк"],rfl⟩,rfl,?_,beforeCash,?_,?_,?_,separate,by decide,?_,⟨rfl,rfl⟩,z,run⟩
    · exact (by decide : 7 < 8)
    · exact (by decide : "новый зачёт" ∉ input.history.2.map Setoff.Notice.id)
    · exact (by decide : "новый зачёт" ∉ docs)
    · exact (by decide : "новый зачёт" ∉ ids)
    · exact ⟨by decide,(by decide : 6 < 8),rfl,rfl,rfl⟩
  have joint := BatchAssigned.agree plan docs source ids "наличные" cash q m input _ x z
    standard seen fresh one good v run
  have bal := BatchAssignedBook.balance plan docs source ids "наличные" cash q
    m input [answer,result] x z rfl joint
  have w : BatchAssignedBook.result plan docs source ids "наличные" cash q m
      input [answer,result] x z standard seen fresh one := ⟨v,joint,bal⟩
  have all := fun d (t : 8 ≤ d) => BatchAfterSetoff.agree plan docs source ids "наличные"
    cash q m input [answer,result] x z d standard seen fresh one rfl (by decide : 0 < 8) t w
  obtain ⟨_,_,_,_,notice,_⟩ := AssignedSetoff.assessed_on (data q m).history.price q.other
    q.basis q.notice (mode m) q.awareness q.early z run
  have actual : z.ledger.applied q.notice.id = n := by
    rw [AssignedSetoff.Result.applied,notice] at used
    exact used
  have total : figures (book q z 8) = (paid,n,0,excess,1350) := by
    unfold book BatchAfterSetoff.ledger
    rw [actual]
    exact numbers
  refine ⟨x,z,w,all,used,left,total,?_⟩
  intro d t
  have progress : BatchAfterCalendar.Progress (book q z 8) (book q z d) :=
    BatchAfterCalendar.each plan docs source ids "наличные" _ 8 d t _ _
  have none : sum Closing.left (book q z 8) = 0 := congrArg (fun x => x.2.2.1) total
  have result := BatchAfterCalendar.stays_closed _ _ progress none
  exact ⟨result.1,result.2.trans (congrArg Prod.fst total)⟩

theorem consumed : exampleAt (limited false none) .sarbash 350 0 400 500 :=
  runCase false none .sarbash 350 0 400 500 BatchAssignedTests.basic rfl

theorem partialCase : exampleAt (limited false (some 100)) .sarbash 100 250 650 250 :=
  runCase false (some 100) .sarbash 100 250 650 250 rfl rfl

theorem informed : exampleAt (limited true none) .sarbash 0 350 750 150 :=
  runCase true none .sarbash 0 350 750 150 BatchAssignedTests.versions.1 rfl

theorem later : exampleAt (limited true none) .plenum54 350 0 400 500 :=
  runCase true none .plenum54 350 0 400 500 BatchAssignedTests.versions.2 rfl


def firstDocs := ["1"]
def newDocs := ["2","1"]
def q8 := request 8 false

theorem archive : ∃ x z,
    BatchAssignedBook.result plan docs source firstDocs "наличные" cash q8 .sarbash
      input [answer,result] x z standard seen fresh one ∧
    BatchAssignedBook.result plan docs source (firstDocs ++ newDocs) "наличные" cash q8 .sarbash
      input [answer,result] x z standard seen fresh one ∧
    z.applied = 350 ∧
    figures (BatchAfterSetoff.ledger plan docs source (firstDocs ++ newDocs) "наличные" q8
      [answer,result] z 8) = (400,350,0,500,1350) := by
  obtain ⟨z,run,_,_,used,_⟩ := checkedOutput q8 .sarbash 350 0 BatchAssignedTests.basic
  obtain ⟨x,_,v⟩ := sameHistory .sarbash
  have checkFirst : AssignedBar.produced (facts plan docs source firstDocs "наличные" cash q8
      .sarbash) z := run
  have good : scope plan docs source firstDocs "наличные" cash q8 .sarbash input :=
    ⟨⟨["банк"],rfl⟩,rfl,by decide,beforeCash,by decide,by decide,by decide,separate,
      by decide,⟨by decide,by decide,rfl,rfl,rfl⟩,⟨rfl,rfl⟩,z,checkFirst⟩
  have joint := BatchAssigned.agree plan docs source firstDocs "наличные" cash q8 .sarbash input
    _ x z standard seen fresh one good v checkFirst
  have old : BatchAssignedBook.result plan docs source firstDocs "наличные" cash q8 .sarbash
      input [answer,result] x z standard seen fresh one :=
    ⟨v,joint,BatchAssignedBook.balance plan docs source firstDocs "наличные" cash q8 .sarbash
      input _ x z rfl joint⟩
  have late : BatchAfterArchive.future source firstDocs newDocs (q8.day-1) := by
    intro i mem
    simp [newDocs] at mem
    rcases mem with rfl|rfl
    · exact Or.inr (by decide)
    · exact Or.inl (by decide)
  obtain ⟨new,_⟩ := BatchAfterArchive.extend plan docs source firstDocs newDocs "наличные"
    cash q8 .sarbash input [answer,result] x z standard seen fresh one good late (by decide) old
  obtain ⟨_,_,_,_,notice,_⟩ := AssignedSetoff.assessed_on (data q8 .sarbash).history.price q8.other
    q8.basis q8.notice .sarbash2016 q8.awareness q8.early z run
  refine ⟨x,z,old,new,used,?_⟩
  rw [AssignedSetoff.Result.applied,notice] at used
  rw [BatchAfterSetoff.ledger,used]
  rfl

end Obligations.Audit.BatchAfterTests
