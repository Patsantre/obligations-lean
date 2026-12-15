import Audit.BatchSetoffBook
import Audit.BatchSetoffProbe

namespace Obligations.Audit.BatchSetoffTests
open Consistency Composition BatchHandoverTests BatchSetoffProbe BatchSetoffSeries BatchSetoffTrace
open BatchRepaymentTests (source ids)
open BatchAfterTests (firstDocs)
open BatchAssignedTests (separate beforeCash)
open BatchSettlementTests (input)
open BatchTimelineTests (answer fresh)
open BatchTimingTests (standard)
open BatchLiabilityTests (seen)
open BatchFieldTests (one)
open BatchAfterBook (Closing)
open BatchPayments (sum)
set_option maxHeartbeats 450000
set_option maxRecDepth 8192

def b1 : Block := ⟨"1з",8,[⟨"1з",⟨7,0⟩,⟨8,0⟩,0,400,100,("подряд","цена")⟩]⟩
def b2 : Block := ⟨"2з",9,[⟨"2з",⟨7,0⟩,⟨9,0⟩,100,500,250,("подряд","цена")⟩]⟩
def threeRows := [b1,b2,⟨"3з",10,[]⟩]
def twoRows := [b1,⟨"2з",9,[]⟩]
theorem run3 : replay (file firstDocs) 0 [first,second,third] = some threeRows := by rfl
theorem run2 : replay (file ids) 0 [first,second] = some twoRows := by rfl

private theorem present (f : File String Unit Nat) (used : Nat) (h : Filing)
    (ok : (assess f used h).toOption.join.isSome = true) :
    ∃ z, AssignedBar.produced (BatchSetoffSeries.input f used h) z := by
  cases eq : assess f used h with
  | error => rw [eq] at ok; contradiction
  | ok r =>
    cases r with
    | none => rw [eq] at ok; contradiction
    | some z => exact ⟨z,eq⟩

private theorem item (keys : List String) (used : Nat) (h : Filing)
    (date : 7 < h.day)
    (old : h.id ∉ BatchLiabilityTests.notices.map Setoff.Notice.id)
    (bank : h.id ∉ docs) (fresh : h.id ∉ keys)
    (ready : BatchClaimChain.ready cash (BatchAssigned.statement plan docs source keys
      "наличные" (request (file keys) used h)))
    (found : (assess (file keys) used h).toOption.join.isSome = true) :
    basis (file keys) BatchSettlementTests.input used h :=
  ⟨⟨["банк"],rfl⟩,rfl,date,beforeCash,old,bank,fresh,separate,(by decide : 0 < 750),ready,
    ⟨rfl,rfl⟩,present _ _ _ found⟩

theorem three : domain (file firstDocs) BatchSettlementTests.input [first,second,third] := by
  have b1 := item firstDocs 0 first (by decide) (by decide) (by decide) (by decide)
    ⟨by decide,by decide,rfl,rfl,rfl⟩ rfl
  have b2 := item firstDocs 100 second (by decide) (by decide) (by decide) (by decide)
    ⟨by decide,by decide,rfl,rfl,rfl⟩ rfl
  have b3 := item firstDocs 350 third (by decide) (by decide) (by decide) (by decide)
    ⟨by decide,by decide,rfl,rfl,rfl⟩ rfl
  refine ⟨rfl,rfl,threeRows,run3,⟨b1,b2,b3,trivial⟩,?_⟩
  exact ⟨by decide,by decide,rfl,by decide,by decide,rfl,by decide,by decide,rfl,trivial⟩

theorem between : domain (file ids) BatchSettlementTests.input [first,second] := by
  have b1 := item ids 0 first (by decide) (by decide) (by decide) (by decide)
    ⟨by decide,by decide,rfl,rfl,rfl⟩ rfl
  have b2 := item ids 100 second (by decide) (by decide) (by decide) (by decide)
    ⟨by decide,by decide,rfl,rfl,rfl⟩ rfl
  refine ⟨rfl,rfl,twoRows,run2,⟨b1,b2,trivial⟩,?_⟩
  exact ⟨by decide,by decide,rfl,by decide,by decide,rfl,trivial⟩

def verified (keys : List String) (fs : List Filing) (used paid left over : Nat) :=
  ∃ x bs, BatchSetoffBook.result (file keys) BatchSettlementTests.input fs [answer,result] x bs
    standard seen fresh one ∧
    let zs := BatchSetoffBook.ledger (file keys) [answer,result] bs 10
    sum Closing.setoff zs = used ∧ sum Closing.paid zs = paid ∧
    sum Closing.left zs = left ∧ sum Closing.excess zs = over

theorem series : verified firstDocs [first,second,third] 350 400 0 0 := by
  obtain ⟨x,_,w,_⟩ := combined
  obtain ⟨bs,v⟩ := BatchSetoffBook.realize (file firstDocs) BatchSettlementTests.input
    [first,second,third] [answer,result] x standard seen fresh one (by simp) three w
  have eq : threeRows = bs := Option.some.inj (run3.symm.trans v.2.1)
  subst bs
  exact ⟨x,_,v,rfl,rfl,rfl,rfl⟩

theorem intervening : verified ids [first,second] 100 650 0 250 := by
  obtain ⟨x,_,w,_⟩ := combined
  obtain ⟨bs,v⟩ := BatchSetoffBook.realize (file ids) BatchSettlementTests.input
    [first,second] [answer,result] x standard seen fresh one (by simp) between w
  have eq : twoRows = bs := Option.some.inj (run2.symm.trans v.2.1)
  subst bs
  exact ⟨x,_,v,rfl,rfl,rfl,rfl⟩


/-- Если запустить второе заявление заново на исходном остатке,
получатся 350 вместо 250. Проверка границ отвергает такой журнал. -/
def reused : Block :=
  ⟨"2з",9,[⟨"2з",⟨7,0⟩,⟨9,0⟩,0,400,350,("подряд","цена")⟩]⟩

theorem restart :
    replay (file firstDocs) 0 [second] = some [reused] ∧
    ¬ checked (paymentsTo (file firstDocs)) 500 750 0 0 [b1,reused] := by
  refine ⟨rfl,?_⟩
  intro h
  have wrong : false = true := h.2.2.2.2.2.1
  contradiction

theorem sameId (b : Block) (dup : b.id = b1.id) :
    ¬ checked (paymentsTo (file firstDocs)) 500 750 0 0 [b1,b] := by
  intro h
  exact h.2.1 (List.mem_cons.mpr (.inl dup.symm))

theorem overlap :
    Setoff.Match.unitCount (journal [b1,reused]) true 0 = 2 ∧
    Setoff.Match.unitCount (journal [b1,reused]) false 400 = 2 ∧
    Setoff.Match.unitCount (journal threeRows) true 0 = 1 ∧
    Setoff.Match.unitCount (journal threeRows) false 400 = 1 :=
  ⟨rfl,rfl,rfl,rfl⟩

end Obligations.Audit.BatchSetoffTests
