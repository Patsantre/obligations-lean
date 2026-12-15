import Audit.BatchAssignedBook
import Audit.BatchRepaymentTests

namespace Obligations.Audit.BatchAssignedTests
open Consistency Composition BatchAssigned BatchHandoverTests
open BatchRepaymentTests (source ids)
open BatchSettlementTests (input)
open BatchTimelineTests (answer fresh)
open BatchTimingTests (standard)
open BatchLiabilityTests (seen)
open BatchFieldTests (one)

set_option maxHeartbeats 3000000
set_option maxRecDepth 8192

def advance : Security.Installments String String :=
  ⟨"возврат","К","Д",1,500,[⟨7,500⟩],by decide,[]⟩

def letter : ClaimTransfer.Notice String String :=
  {deal := "переход",right := "подряд",sender := "К",addressedTo := "Д",
   namedCreditor := "плательщик",identifiesScope := true,form := .signedPaper,
   sent := ⟨6,1⟩,delivery := .received ⟨6,2⟩}

def request (day : Nat) (notified : Bool) : Request String :=
  let schedule := Delay.Schedule.ofInstallments "заём" "просрочка" advance 8 ⟨day,0⟩
  let active := Setoff.Claim.ofInstallments "заём" "рубль" advance
  let passive : Setoff.Claim String :=
    {target := ⟨"подряд","цена","Д","К"⟩,subject := .money "рубль",term := .dated [⟨⟨1,0⟩,1000⟩]}
  {day,currency := "рубль",letters := if notified then [letter] else [],
   other := {duties := [⟨{schedule},true⟩]},
   basis := ⟨"основание возврата",active.target,⟨1,0⟩,true⟩,
   notice := {
     id := "новый зачёт",declarant := "Д",recipient := "плательщик",
     delivery := .received day,active,passive}}

def data (q : Request String) (reading : WireConsistency.Reading) :=
  facts plan docs source ids "наличные" cash q reading

noncomputable def assess (q : Request String) (reading := WireConsistency.Reading.sarbash) :=
  let a := data q reading
  AssignedSetoff.assessOn a.history.price q.other q.basis q.notice a.reading.1 q.awareness q.early

noncomputable def check (q : Request String) (reading := WireConsistency.Reading.sarbash) :=
  (assess q reading).map (Option.map (fun z =>
    (z.retained,z.holderBefore,z.applied,z.holderRemaining)))

theorem basic : check (request 8 false) = .ok (some (250,350,350,0)) := by rfl
theorem paid : check (request 9 false) = .ok (some (250,0,0,0)) := by rfl

theorem versions :
    check (request 8 true) = .ok (some (250,350,0,350)) ∧
    check (request 8 true) .plenum54 = .ok (some (250,350,350,0)) := ⟨rfl,rfl⟩


open BatchMixedPayments (model checked)
def mixedAt (mode : WireConsistency.Reading) := model standard seen mode plan fresh one docs

theorem sameHistory (mode : WireConsistency.Reading) :
    ∃ x, Witness mixed input ([answer,result],x) ∧ Witness (mixedAt mode) input ([answer,result],x) := by
  obtain ⟨x,_,w,_⟩ := combined
  have v := w.1.2.1
  have atMode : checked standard seen mode input.history.2 plan input.history.1
      (BatchWires.unique docs) [answer,result] := by
    exact ⟨⟨by cases mode <;> rfl,v.1.2⟩,v.2⟩
  exact ⟨x,w,⟨w.1.1,atMode,BatchMixedPayments.assemble standard seen mode _ _ plan _ _ atMode
    w.1.1.2.1⟩,w.2⟩

theorem beforeCash : ∀ n ∈ input.history.2, ∀ t, n.delivered = some t → t.day < cash.history.day := by
  change ∀ n ∈ BatchLiabilityTests.notices, _
  intro n h t hit
  simp only [BatchLiabilityTests.notices,List.mem_cons,List.not_mem_nil,or_false] at h
  rcases h with rfl|rfl|rfl|rfl <;> cases hit <;> decide

theorem separate : ∀ t ∈ input.history.1.duties, t.target ≠ (request 8 false).notice.active.target := by
  intro t h
  change t ∈ [BatchSettlementTests.extra,BatchLiabilityTests.duty "поставка" BatchLiabilityTests.price,
    BatchLiabilityTests.duty "аванс" BatchLiabilityTests.advance] at h
  simp only [List.mem_cons,List.not_mem_nil,or_false] at h
  rcases h with rfl|rfl|rfl <;> decide

theorem checkedOutput (q : Request String) (m : WireConsistency.Reading) (n b : Nat)
    (value : check q m = .ok (some (250,350,n,b))) :
    ∃ z, AssignedBar.produced (data q m) z ∧ z.retained = 250 ∧ z.holderBefore = 350 ∧
      z.applied = n ∧ z.holderRemaining = b := by
  unfold check at value
  cases h : assess q m with
  | error e => rw [h] at value; contradiction
  | ok v =>
    cases v with
    | none => simp [h,Except.map] at value
    | some z =>
      rw [h] at value
      simp only [Except.map,Option.map,Except.ok.injEq,Option.some.injEq,Prod.mk.injEq] at value
      exact ⟨z,h,value⟩

def tested (notified : Bool) (m : WireConsistency.Reading) (n b : Nat) :=
    ∃ x z, Witness mixed input ([answer,result],x) ∧ Witness (mixedAt m) input ([answer,result],x) ∧
      BatchAssignedBook.result plan docs source ids "наличные" cash (request 8 notified) m
        input [answer,result] x z standard seen fresh one ∧
      z.applied = n ∧ z.holderRemaining = b

theorem common (notified : Bool) (m : WireConsistency.Reading) (n b : Nat)
    (value : check (request 8 notified) m = .ok (some (250,350,n,b))) :
    tested notified m n b := by
  obtain ⟨z,run,_,_,used,left⟩ := checkedOutput _ m n b value
  obtain ⟨x,w,v⟩ := sameHistory m
  have good : scope plan docs source ids "наличные" cash (request 8 notified) m input := by
    refine ⟨⟨["банк"],rfl⟩,rfl,?_,beforeCash,?_,?_,?_,separate,by decide,?_,⟨rfl,rfl⟩,z,run⟩
    all_goals first | (cases notified <;> decide) |
      (cases notified <;> exact ⟨by decide,by decide,rfl,rfl,rfl⟩)
  have joint := BatchAssigned.agree plan docs source ids "наличные" cash _ m input _ x z
    standard seen fresh one good v run
  have bal := BatchAssignedBook.balance plan docs source ids "наличные" cash (request 8 notified)
    m input [answer,result] x z rfl joint
  exact ⟨x,z,w,v,⟨v,joint,bal⟩,used,left⟩

theorem primary : tested false .sarbash 350 0 := common false .sarbash 350 0 basic
theorem informed : tested true .sarbash 0 350 := common true .sarbash 0 350 versions.1
theorem later : tested true .plenum54 350 0 := common true .plenum54 350 0 versions.2

def barred :=
  let q := request 8 false
  {q with notice := {q.notice with active := {q.notice.active with limitationExpired := .decided true ⟨7,0⟩}}}

theorem expired : check barred = .ok (some (250,350,0,350)) ∧
    check barred .plenum54 = .ok (some (250,350,0,350)) := ⟨rfl,rfl⟩

theorem repeatedCounter (q : Request String)
    (collision : q.notice.active.target = BatchLiabilityTests.first.active.target) :
    ¬ scope plan docs source ids "наличные" cash q .sarbash input := by
  rintro ⟨_,_,_,_,_,_,_,freshDebt,_⟩
  exact freshDebt (BatchLiabilityTests.duty "аванс" BatchLiabilityTests.advance)
    (List.Mem.tail _ (List.Mem.tail _ (List.Mem.head _))) collision.symm

end Obligations.Audit.BatchAssignedTests
