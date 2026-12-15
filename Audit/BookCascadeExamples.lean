import Audit.BookCascadeAgreement
namespace Obligations.Audit.BookCascade
open BookRefund BookImpute
open BookApportion (Amounts distinct uniqueNames)
open Surety (Moment)
open ClaimTransfer.Statutory (Evidence)
set_option maxRecDepth 8192
set_option maxHeartbeats 2000000

open BookUndue (proof stamp origin)
def names := ["часть","B","C"]
def groupsFor (i : Nat) : Groups :=
  match i with
  | 1 => [["часть","B"],["C"]]
  | 2 => [["B"],["часть","C"]]
  | 3 => [["C"]]
  | 4 => [["часть"]]
  | 5 => [["B","C"],["часть"]]
  | _ => [names]

def basisFor (i : Nat) : Basis :=
  match i with
  | 1 => .ordinary (fun j => ⟨false,if j = "C" then 6 else 5⟩)
  | 2 => .ordinary (fun j => ⟨false,if j = "B" then 4 else 5⟩)
  | 3 => .directed "C"
  | 4 => .directed "часть"
  | 5 => .ordinary (fun j => ⟨decide (j = "часть"),5⟩)
  | _ => .ordinary (fun _ => ⟨false,5⟩)

def policy (i : Nat) (id : String) : Facts :=
  ⟨BookRefundOrder.general,basisFor (if i = 4 ∧ id = "W2" then 0 else i)⟩

def event (n i : Nat) (late : Bool) : Step :=
  ⟨⟨if late then "W2" else "W1",⟨12,if late then 4 else 3⟩,"Ц","наследник",n,names⟩,
    groupsFor (if i = 4 ∧ late then 0 else i)⟩

def steps (n i : Nat) := [event 2 i false,event n i true]

def rows (id : String) (ss : List Step) (b : Amounts) : List BookUndue.Row :=
  match ss with
  | [] => []
  | s::tail =>
    let amount := allocate s b id
    let rest := rows id tail (next s b)
    if amount = 0 then rest else
      ⟨id,s.wire.id,s.wire.time,⟨s.wire.sender,s.wire.receiver,amount⟩⟩::rest

def inputs (a b c : Nat) : Amounts :=
  fun j => if j = "часть" then a else if j = "B" then b else if j = "C" then c else 0
def sources (b : Amounts) := names.map fun i => origin (tx i) (proof (b i))
def reports (ss : List Step) (b out : Amounts) :=
  names.map fun i => Case.mk (tx i) (proof (b i)) (rows i ss b) (out i)

theorem three_cases :
    verify (stamp 13) (stamp 13) (sources (inputs 4 2 2))
      (reports (steps 3 4) (inputs 4 2 2) (inputs 1 1 1)) (steps 3 4) (policy 4) = true ∧
    result (steps 2 4) (inputs 4 2 2) = .error ("W2",⟨"часть",4,6⟩) ∧
    result (steps 3 0) (inputs 4 2 2) = .error ("W1",⟨"B",4,8⟩) :=
  ⟨rfl,rfl,rfl⟩

end Obligations.Audit.BookCascade
