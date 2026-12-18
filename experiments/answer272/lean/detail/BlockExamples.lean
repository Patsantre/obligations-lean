import Options272
namespace Ledger.Detail
set_option autoImplicit false
set_option maxRecDepth 16000
set_option maxHeartbeats 6000000

def input051 (s n : Nat) : Row := [1,20,0,20,0,0,s,0,n]
def case051 (s : Nat) : Block := ⟨input051 s 30,[[1,0,30,60,10]]⟩

theorem lost_identity :
    let v := input051 2 30
    let vs := versions (vary 51) v
    let both := [case051 0,case051 1]
    let less := [case051 0]
    accepts (P051 v) [[0,0,0,0,0]] = true ∧
    issue P051 v vs both = some (.single 30) ∧
    literal P051 v vs (flatten less) = true ∧
    verify P051 v vs less = false ∧
    issue P051 v vs less = none :=
  ⟨rfl,rfl,rfl,rfl,rfl⟩

def input134 (link : Nat) := [1,14,0,14,0,0,0,0,link]

theorem reason134 :
    let v := input134 2
    let vs := versions (vary 134) v
    let s := [[2,0]]
    let d := [Block.mk (input134 0) [[3,0]],Block.mk (input134 1) s]
    answer (P134 v) s = some (readOne 0) ∧
    literal P134 v vs s = false ∧
    issue P134 v vs d = some (.single 0) ∧
    literal P134 v vs [[2,0],[3,0]] = true :=
  ⟨rfl,rfl,rfl,rfl⟩

def input141 (support : Nat) := [1,41,0,41,0,0,support,32,7]
theorem action141 :
    let v := input141 2
    let vs := versions (vary 141) v
    let s := [[0,1,0]]
    let d := [Block.mk (input141 0) s,Block.mk (input141 1) [[0,5,0]]]
    answer (P141 v) s = some (readOne 0) ∧
    literal P141 v vs s = false ∧
    issue P141 v vs d = some (.single 0) ∧
    literal P141 v vs [[0,5,0],[0,1,0]] = true :=
  ⟨rfl,rfl,rfl,rfl⟩

def input219 (b : Nat) := [1,4,0,4,0,0,1,b,3,0]
theorem status219 :
    let v := input219 2
    let vs := versions (vary 219) v
    let s := [[2,200,200],[2,201,201]]
    let d := [Block.mk (input219 0) [[0,200,200]],Block.mk (input219 1) [[1,201,201]]]
    accepts (expanded219 v) s = true ∧
    literal expanded219 v vs s = false ∧
    verify expanded219 v vs d = true ∧
    issue expanded219 v vs d = none ∧
    verify expanded219 v vs [d.headD ⟨[],[]⟩] = false :=
  ⟨rfl,rfl,rfl,rfl,rfl⟩

end Ledger.Detail
