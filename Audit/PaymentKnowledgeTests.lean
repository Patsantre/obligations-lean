import Audit.PaymentKnowledgeJoint
import Audit.SettlementSearchTests

namespace Obligations.Audit.PaymentKnowledgeTests
open Consistency Composition PaymentKnowledge PaymentKnowledgeRegistry SettlementPaths
open SettlementSearchTests (charge penny)
open RegistryEvidence (Notice)
set_option maxHeartbeats 3000000
set_option maxRecDepth 8192

def doc (occurred received id cash : Nat) : Notice (DocumentArchive.Line Unit) :=
  ⟨⟨received,0⟩,⟨⟨⟨occurred,0⟩,()⟩,id,cash⟩⟩

def book : Archive Unit :=
  [doc 6 10 1 20,doc 7 9 2 40,doc 8 8 3 50,doc 6 6 1 20]
def date (cut known : Nat) : Date := ⟨(),⟨cut,0⟩,⟨known,0⟩,()⟩
def report : Bool × Bool → Date
  | (false,false) => date 7 7
  | (false,true) => date 7 9
  | (true,false) => date 8 8
  | (true,true) => date 8 10

def ids := [(false,false),(false,true),(true,false),(true,true)]
def who (_ : Bool × Bool) := ()
def start (_ : Unit) := some 90
def read (cut known : Nat) := paid book (date cut known) ()
def assess (xs : Archive Unit) (r : SettlementReview.Record) (n : Option Nat) (a : Date) :=
  PaymentKnowledgeRegistry.check xs (fun _ => n) report a [] (fun _ => r) [()] ids

theorem twoClocks :
    read 7 7 = 20 ∧ read 7 9 = 60 ∧ read 8 8 = 70 ∧ read 8 9 = 110 ∧ read 8 10 = 110 ∧
    extra book (date 7 7) (date 7 9) () = 40 ∧
    extra book (date 7 9) (date 8 10) () = 50 ∧
    extra book (date 8 8) (date 8 10) () = 40 ∧
    additions book (date 8 9) (date 8 10) = [] :=
  ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩

theorem closing :
    net book start who report (false,false) = some 70 ∧
    net book start who report (false,true) = some 30 ∧
    net book start who report (true,false) = some 20 ∧
    net book start who report (true,true) = some 0 := ⟨rfl,rfl,rfl,rfl⟩

theorem checks :
    assess book charge (some 90) (date 8 10) = true ∧
    assess book charge (some 70) (date 8 10) = false ∧
    assess book charge (some 90) (date 8 9) = false ∧
    assess book penny none (date 8 10) = true ∧
    assess book penny (some 0) (date 8 10) = false ∧
    assess (doc 6 11 1 99 :: book) charge (some 90) (date 8 10) = true ∧
    assess (doc 6 11 1 99 :: book) charge (some 90) (date 8 11) = false :=
  ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩

theorem simultaneous :
    ∃ out, Witness (combined book start who report [] (fun _ => charge)) (date 8 10) out :=
  ((PaymentKnowledgeRegistry.check_iff book start who report (date 8 10) [] (fun _ => charge)
    [()] ids (by intro i; cases i; decide)
    (by rintro ⟨i,j⟩; cases i <;> cases j <;> decide)).mp checks.1).2

end Obligations.Audit.PaymentKnowledgeTests
