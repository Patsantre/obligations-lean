import Audit.SettlementWitness
import Audit.SettlementSearchTests

namespace Obligations.Audit.SettlementWitnessTests
open SettlementWitness SettlementPaths SettlementSearchTests

def fields (r : SettlementReview.Record) (d : Option Nat) (c : Nat) :
    Option (List (Option (Option Nat)) × List Bool) :=
  (solve r c date d).map fun out => (keys.map out.report,ids.map fun i => (out.answers i).isSome)

def posted (d paid left over : Nat) :=
  some ([d,paid,left,over].map (fun n => some (some n)),[true,true,true])

def tests : List Bool := [
  fields penny none 1 == some ([some none,none,none,none],[true,false,false]),
  fields penny (some 0) 1 == none,
  fields (.award (penalty 0 0) .bookGap) (some 0) 1 == posted 0 0 0 1,
  fields filed (some 7) 3 == posted 7 3 4 0,
  fields filed (some 8) 3 == none,
  fields losses (some 2) 3 == posted 2 2 0 1,
  fields charge (some 50) 10 == posted 50 10 40 0,
  fields charge (some 70) 10 == none,
  fields charge (some 90) 10 == posted 90 10 80 0]

#eval show IO Unit from do
  unless tests.all id do throw (IO.userError s!"Ошибка в результатах поиска {tests}")

end Obligations.Audit.SettlementWitnessTests
