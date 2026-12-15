import Audit.BatchIdentityFields
import Audit.BatchFields
import Audit.BatchParagraphTests

namespace Obligations.Audit.BatchFieldTests
open Consistency Composition BatchLiability BatchLiabilityTests BatchParagraphs BatchFields
open BatchParagraphTests (assessment)
set_option maxHeartbeats 8000000
set_option maxRecDepth 8192

def revised : Damages.File String String :=
  {file with heads := [⟨"ущерб",⟨2,0⟩,.decided true ⟨2,0⟩,.actual (.established 30 ⟨2,0⟩)⟩]}
def alternative : Query String := {query with file := revised}
noncomputable def other : History String := ⟨account,revised,accrued,⟨30,0,0,0⟩,[],[],[]⟩

theorem valid : Valid alternative seen other := by
  obtain ⟨a,b,c,d,e,f,g,h,i,j,k,l,m,n,_⟩ := BatchLiabilityTests.admissible
  exact ⟨a,b,c,d,e,f,g,h,i,j,k,l,m,n,rfl⟩

def mixed : Bool → Query String
  | false => query
  | true => alternative

theorem two_files : (BatchParagraphs.model mixed seen).admissible assessment ∧
    ∃ o, Witness (BatchParagraphs.model mixed seen) assessment o ∧
      (o.views false).1 = 500 ∧ (o.views true).1 = 500 ∧
      (o.views false).2.damages = .ok 17 ∧ (o.views true).2.damages = .ok 27 ∧
      (o.losses false).net = 20 ∧ (o.losses true).net = 30 := by
  obtain ⟨v,j,_,d⟩ := combined
  obtain ⟨u,h,w⟩ := DefaultInterestConsistency.interest_realizable
    ⟨other,seen,seen,()⟩ valid
  let views : Bool → Output String := fun b => (500,if b then u else v)
  let losses : Bool → Damages.Loss := fun b => if b then other.loss else details.loss
  let o : Outcome Bool String := ⟨ledger,views,losses⟩
  have ok : joint seen book notices seen mixed (ledger,views) := by
    refine ⟨j.1,j.2.1,?_⟩
    intro b
    cases b
    · exact j.2.2 ()
    · exact ⟨(j.2.2 ()).1,other,⟨rfl,history,posted,rfl⟩,valid,h,w⟩
  have damages : u.damages = .ok 27 := by
    rw [h.1]
    change Except.ok (ε := Damages.DefaultInterest.Issue String)
      (30-accrued.amount-0-(0-accrued.amount)) = .ok 27
    rw [charges]
  refine ⟨(BatchParagraphs.admissible ..).mpr ⟨rfl,
    (criterion seen book notices seen mixed).mpr ⟨_,ok⟩⟩,
    o,(BatchParagraphs.exact mixed seen assessment o).mpr ⟨ok,?_⟩,rfl,rfl,d,damages,rfl,rfl⟩
  intro b
  cases b
  · exact ⟨details,⟨rfl,history,posted,rfl⟩,BatchLiabilityTests.admissible,rfl⟩
  · exact ⟨other,⟨rfl,history,posted,rfl⟩,valid,rfl⟩

theorem incompatible : ¬ ∃ x, Witness (BatchFields.model mixed seen) assessment x := by
  obtain ⟨o,w,_,_,_,_,a,b⟩ := two_files.2
  apply (conflict mixed o seen assessment w).mpr
  refine ⟨false,true,rfl,?_⟩
  intro eq
  have absurd : (20 : Nat) = 30 :=
    a.symm.trans ((congrArg (fun r : Row String => r.2.net) eq).trans b)
  contradiction

def repeated (_ : Bool) := query
def source : Source String := ⟨fun _ => terms,fun _ => file,fun _ _ => 0⟩

theorem duplicate : (BatchFields.model repeated seen).admissible assessment ∧
    ∃ x, Witness (BatchFields.model repeated seen) assessment x ∧
      x.2 (key query) = some (row x.1 true) ∧ x.2 (query.key,⟨8,0⟩) = none := by
  obtain ⟨v,j,_⟩ := combined
  have ok : (BatchParagraphs.model repeated seen).admissible assessment :=
    (BatchParagraphs.admissible ..).mpr ⟨rfl,(criterion seen book notices seen repeated).mpr
      ⟨(ledger,fun _ => (500,v)),j.1,j.2.1,fun _ => j.2.2 ()⟩⟩
  obtain ⟨⟨p,t⟩,w⟩ := BatchFields.realizable repeated seen source (fun _ => ⟨rfl,rfl,rfl⟩) assessment ok
  have r := ((BatchFields.exact repeated p seen assessment t).mp w).2
  refine ⟨ok,(p,t),w,(r _ _).mpr ⟨true,rfl,rfl⟩,?_⟩
  change t _ = none
  cases e : t (query.key,⟨8,0⟩) with
  | none => rfl
  | some z =>
    obtain ⟨i,same,_⟩ := (r _ _).mp e
    have impossible : (7 : Nat) = 8 := congrArg (fun k : Key String => k.2.day) same
    contradiction

open BatchIdentityFields (Archive Request queries combine)

def archive : Archive String :=
  ⟨fun r => {terms with ref := r},fun r => {file with ref := r},fun _ _ => 0,fun _ => rfl,fun _ => rfl⟩
def one (_ : Unit) : Request String := (terms.ref,seen)
def twice (_ : Bool) : Request String := (terms.ref,seen)

theorem merged : ∃ z, Witness (BatchFields.model (queries archive (combine one twice)) seen) assessment z ∧
    ∃ r, z.2 (key query) = some r ∧ r.1.1 = 500 ∧ r.1.2.interest = .ok 3 ∧ r.1.2.damages = .ok 17 := by
  obtain ⟨o,w,_,bal,interest,damages,_⟩ := BatchParagraphTests.example_case.2
  obtain ⟨t,r⟩ := (records_iff (queries archive one) o).mpr
    (BatchIdentityFields.consistent archive one seen assessment o w)
  have x := (BatchFields.exact (queries archive one) o seen assessment t).mpr ⟨w,r⟩
  obtain ⟨y,h,_⟩ := duplicate.2
  obtain ⟨z,k,union⟩ := BatchIdentityFields.merge archive one seen twice assessment (o,t) y x h
  exact ⟨z,k,row o (), (union _ _).mpr (Or.inl ((r _ _).mpr ⟨(),rfl,rfl⟩)),bal,interest,damages⟩

end Obligations.Audit.BatchFieldTests
