import Audit.BookTraceLoanAllocatedCheck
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


namespace Capital
open Surety.Deadline Surety.Lifecycle

namespace Allocated
open Normal
variable {I J : Type} (fs : I → Desk.Form Party Bank) (held : I → Bool)
  (atFile : J → I) (cs : J → Contract) (r : Timing.Reading)

def uniform (C : (I → Cash → Nat) → Prop) :=
  ∃ rows : J → Row,
    (∀ j, sourced (fs (atFile j)) (cs j) r (rows j)) ∧
    joint fs held atFile (fun j => Linked.brief (fs (atFile j)) (Timing.project r (cs j)))
      (fun _ => ()) (fun j => (rows j).query) (fun j => (rows j).result) C

def compare : Option Row → Option Row → Bool
  | some a, some b =>
    if decide (fieldsOf a.query = fieldsOf b.query)
    then decide (floorAt a.query a.result ≤ ceilingAt b.query b.result)
    else true
  | _,_ => false

theorem compare_iff (a b : Row) :
    compare (some a) (some b) = true ↔
      (a.query = b.query → floorAt a.query a.result ≤ ceilingAt b.query b.result) := by
  simp only [compare,decide_eq_true_eq,fields_exact]
  split
  · next h =>
      have eq := (fields_exact ..).mp (of_decide_eq_true h)
      simp [eq]
  next h =>
    have ne : a.query ≠ b.query := fun eq => h (decide_eq_true ((fields_exact ..).mpr eq))
    simp [ne]

def allPairs (js : List J) :=
  let rows := js.map fun j => read (fs (atFile j)) (cs j) r
  rows.all fun x => rows.all (compare x)

theorem pairs_exact (js : List J) (all : ∀ j, j ∈ js) :
    allPairs fs atFile cs r js = true ↔
      ∃ rows : J → Row, (∀ j, sourced (fs (atFile j)) (cs j) r (rows j)) ∧
        compatibleClaims (fun _ => ()) (fun j => (rows j).query) (fun j => (rows j).result) := by
  simp only [allPairs,List.all_eq_true,List.mem_map,← read_exact]
  constructor
  · intro test
    have find (j) : ∃ o, read (fs (atFile j)) (cs j) r = some o := by
      have self := test _ ⟨j,all j,rfl⟩ _ ⟨j,all j,rfl⟩
      cases h : read (fs (atFile j)) (cs j) r with
      | none => rw [h] at self; contradiction
      | some o => exact ⟨o,rfl⟩
    refine ⟨fun j => (find j).choose,fun j => (find j).choose_spec,?_⟩
    intro i j _
    have p := test _ ⟨i,all i,rfl⟩ _ ⟨j,all j,rfl⟩
    rw [(find i).choose_spec,(find j).choose_spec,compare_iff] at p
    exact p
  rintro ⟨rows,ok,h⟩ _ ⟨i,_,rfl⟩ _ ⟨j,_,rfl⟩
  rw [ok i,ok j,compare_iff]
  exact h i j rfl

def verify (test : (I → Cash → Nat) → Bool) (ids : List I) (js : List J) :=
  testCash fs held ids test && allPairs fs atFile cs r js

theorem verify_exact (test : (I → Cash → Nat) → Bool) (ids : List I) (js : List J)
    (allFiles : ∀ i, i ∈ ids) (allClaims : ∀ j, j ∈ js) :
    verify fs held atFile cs r test ids js = true ↔
      uniform fs held atFile cs r (fun x => test x = true) := by
  rw [verify,testCash,Bool.and_eq_true,Bool.and_eq_true,primary105 _ _ _ allFiles,
    pairs_exact _ _ _ _ _ allClaims]
  constructor
  · rintro ⟨⟨h,c⟩,rows,ok,p⟩
    exact ⟨rows,ok,(joint_exact _ _ _ _ _ _ _ _
      (fun j => ask_valid _ _ _ (ok j).2.2)).mpr ⟨h,c,p⟩⟩
  rintro ⟨rows,ok,h⟩
  obtain ⟨base,money,pairs⟩ := (joint_exact _ _ _ _ _ _ _ _
    (fun j => ask_valid _ _ _ (ok j).2.2)).mp h
  exact ⟨⟨base,money⟩,rows,ok,pairs⟩
end Allocated

end Capital
end OriginTrace
end Obligations.Audit.BookFill.Intake
