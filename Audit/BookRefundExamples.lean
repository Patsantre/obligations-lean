import Audit.BookRefundSearch
namespace Obligations.Audit.BookRefund
open BookUndue BookApportion
open Surety (Moment)
open ClaimTransfer.Statutory (Evidence)
set_option maxRecDepth 8192
set_option maxHeartbeats 2000000

def tx (id : String) := {payment 110 15 (some 115) with id := id}
def bank (n : Nat) (mode : Nat) : Wire :=
  ⟨"возврат",⟨12,3⟩,if mode = 4 then "другой" else "Ц","наследник",n,
   match mode with
   | 0 => ["часть","второй"]
   | 1 => ["часть"]
   | 2 => ["второй"]
   | 3 => []
   | _ => ["часть","второй"]⟩

def wires (n mode : Nat) :=
  if mode = 5 then [bank n mode,{bank n mode with units := n+1}] else [bank n mode]

def journal (id : String) (n : Nat) : List Row :=
  if n = 0 then [] else [{refund n with right := id}]

def exampleFile (id : String) (n : Nat) : File :=
  ⟨tx id,proof n,(List.range (n+1)).map (journal id)⟩

def catalog (a b : Nat) := [origin (tx "часть") (proof a),origin (tx "второй") (proof b)]

def plans (a b n mode : Nat) :=
  solve (stamp 13) (stamp 13) (catalog a b) (wires n mode)
    [exampleFile "часть" a,exampleFile "второй" b]

def first (n : Nat) : Case := ⟨tx "часть",proof 6,journal "часть" n,6-n⟩
def second (n : Nat) : Case := ⟨tx "второй",proof 6,journal "второй" n,6-n⟩
def verify := audit (stamp 13) (stamp 13) (catalog 6 6)

theorem collision :
    verify [first 4] [bank 4 0] = true ∧ verify [second 4] [bank 4 0] = true ∧
    verify [first 4,second 4] [bank 4 0] = false ∧
    verify [first 4,second 4] [bank 4 0,{bank 4 0 with id := "запас"}] = false ∧
    verify [first 2,second 2] [bank 4 0] = true ∧
    verify [first 2,second 2] [bank 4 1] = false := ⟨rfl,rfl,rfl,rfl,rfl,rfl⟩

theorem two_splits :
    verify [first 1,second 3] [bank 4 0] = true ∧
    verify [first 3,second 1] [bank 4 0] = true ∧
    outstanding [first 1,second 3] = 8 ∧ outstanding [first 3,second 1] = 8 ∧
    (first 1).remaining ≠ (first 3).remaining := ⟨rfl,rfl,rfl,rfl,by decide⟩

end Obligations.Audit.BookRefund
