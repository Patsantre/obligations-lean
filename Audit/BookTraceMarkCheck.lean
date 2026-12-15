import Audit.BookTracePortion
namespace Obligations.Audit.BookFill.Intake
open Consistency Composition Paragraphs ParagraphSources RegistryIdentity BookReadings BookChronology
open BookSuretyPayment
open Surety (Moment ConsecutivePayments PostedPayments)
variable {Id Party : Type} [DecidableEq Id] [DecidableEq Party]

namespace OriginTrace
open Origin Versions
variable {Bank : Type} [DecidableEq Bank] (z : Packet Party Bank)
set_option maxHeartbeats 800000
set_option maxRecDepth 8192


open Surety.Deadline
variable {I J : Type} (fs : I → Desk.Form Party Bank) (held : I → Bool)
  (atFile : J → I) (m : J → Marking)

local notation "X" => (fun j => brief (fs (atFile j)) (m j))
local notation "U" => requestList fs atFile X
local notation "D" => (fun j => assessed (fs (atFile j)) (m j) ((U) j))

inductive Detail where
  | none | portions | dated
  deriving DecidableEq

def Detail.space : Detail → Type
  | .none => Unit
  | .portions => Band → Prop
  | .dated => Mark → Prop

def evidenceKey : (mode : Detail) → Marking → mode.space
  | .none,_ => ()
  | .portions,x => parts x
  | .dated,x => fun b => b ∈ x.rows

def markedSolution (mode : Detail) (C : (I → Cash → Nat) → Prop) :=
  (∀ j, marksWellFormed (m j)) ∧
  detailed fs held atFile X (fun j => evidenceKey mode (m j)) D C

structure ClaimRow where
  question : Request
  info : Marking
  result : Protected

def claimRow (j : J) : ClaimRow :=
  let u := (U) j
  ⟨u,m j,assessed (fs (atFile j)) (m j) u⟩

def sameDetail (mode : Detail) (a b : Marking) :=
  match mode with
  | .none => true
  | .portions => samePartsList (a.rows.map Mark.part) (b.rows.map Mark.part)
  | .dated => a.rows.all (fun x => decide (x ∈ b.rows)) && b.rows.all (fun x => decide (x ∈ a.rows))

theorem sameDetail_exact (mode : Detail) (a b : Marking) :
    sameDetail mode a b = true ↔ evidenceKey mode a = evidenceKey mode b := by
  cases mode
  · exact ⟨fun _ => rfl,fun _ => rfl⟩
  · exact samePartsList_exact a b
  simp only [sameDetail,Bool.and_eq_true,List.all_eq_true,decide_eq_true_eq]
  change _ ↔ (fun x => x ∈ a.rows) = (fun x => x ∈ b.rows)
  constructor
  · intro h
    exact funext fun x => propext ⟨h.1 x,h.2 x⟩
  intro e
  exact ⟨fun x => (congrFun e x).mp,fun x => (congrFun e x).mpr⟩

def pairCheck (mode : Detail) (a b : ClaimRow) :=
  if sameDetail mode a.info b.info && decide (fieldsOf a.question = fieldsOf b.question)
  then decide (floorAt a.question a.result ≤ ceilingAt b.question b.result)
  else true

theorem pairCheck_exact (mode : Detail) (a b : ClaimRow) :
    pairCheck mode a b = true ↔
      (evidenceKey mode a.info = evidenceKey mode b.info → a.question = b.question →
        floorAt a.question a.result ≤ ceilingAt b.question b.result) := by
  unfold pairCheck
  split
  · next h =>
      simp only [Bool.and_eq_true,sameDetail_exact,decide_eq_true_eq,fields_exact] at h
      rw [decide_eq_true_eq]
      exact ⟨fun l _ _ => l,fun f => f h.1 h.2⟩
  · next h =>
      simp only [Bool.and_eq_true,sameDetail_exact,decide_eq_true_eq,fields_exact] at h
      exact ⟨fun _ a b => (h ⟨a,b⟩).elim,fun _ => rfl⟩

def testMarks (mode : Detail) (test : (I → Cash → Nat) → Bool) (ids : List I) (js : List J) :=
  let rows := js.map (claimRow fs atFile m)
  testCash fs held ids test &&
    (js.all (fun j => (m j).rows.all (fun x => decide (x.part.first ≤ x.part.past))) &&
    rows.all (fun a => rows.all (pairCheck mode a)))

theorem testMarks_exact (mode : Detail) (test : (I → Cash → Nat) → Bool)
    (ids : List I) (js : List J) (allFiles : ∀ i, i ∈ ids) (allClaims : ∀ j, j ∈ js) :
    testMarks fs held atFile m mode test ids js = true ↔
      markedSolution fs held atFile m mode (fun x => test x = true) := by
  simp only [testMarks,testCash,Bool.and_eq_true,primary105 _ _ _ allFiles,List.all_eq_true,
    List.mem_map,decide_eq_true_eq,pairCheck_exact,markedSolution,detailed_exact]
  constructor
  · rintro ⟨⟨good,c⟩,well,pairs⟩
    exact ⟨fun j => well j (allClaims j),good,c,fun i j =>
      pairs _ ⟨i,allClaims i,rfl⟩ _ ⟨j,allClaims j,rfl⟩⟩
  rintro ⟨well,good,c,pairs⟩
  refine ⟨⟨good,c⟩,fun i _ => well i,?_⟩
  rintro _ ⟨i,_,rfl⟩ _ ⟨j,_,rfl⟩
  exact pairs i j

end OriginTrace
end Obligations.Audit.BookFill.Intake
