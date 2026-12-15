import Audit.BookLodgeTraceTable
namespace Obligations.Audit.BookLodgeTrace
open Deposit BookLodging
variable {v : Venue} {day : Nat}

def sample (ed : Edition) (venue : Venue) (xs : Rows) :=
  submit 1 (v := venue) ⟨ed,.legal ⟨true,true,false,false,false,false⟩,10,xs,2,
    .sarbashProposal,5⟩

def clash : Rows := [(2,.creditorAsks),(3,.debtorAsks)]

theorem regimes :
    (sample .book2016 .notary clash).map state = some .debtor ∧
    (sample .sinceJune2018 .notary clash).map state = none ∧
    (sample .sinceJune2018 (.court true) clash).map state = some .disputed :=
  ⟨rfl,rfl,rfl⟩

theorem refund_time :
    let r := sample .book2016 .notary (clash ++ [(4,.refundDebtor)])
    r.map (fun d => d.credited 3) = some 10 ∧ r.map (fun d => d.credited 4) = some 0 ∧
    r.map (fun d => d.incomePaidTo 4 2 .sarbashProposal) = some (some (.debtor,2)) :=
  ⟨rfl,rfl,rfl⟩

theorem proposal :
    let r := sample .book2016 (.court true) [(1,.creditorAsks),(2,.payCreditor)]
    r.map (fun d => d.incomePaidTo 2 2 .legalRule) = some none ∧
    r.map (fun d => d.incomePaidTo 2 2 .sarbashProposal) = some (some (.creditor,2)) ∧
    r.map (fun d => d.notified) = some false :=
  ⟨rfl,rfl,rfl⟩

theorem unsupported :
    route .book2016 .money .notary (.legal ⟨false,false,false,false,true,false⟩) = .noBasisHere ∧
    route .book2016 .money .notary (.legal ⟨true,false,true,false,false,false⟩) = .noBasisHere ∧
    route .book2016 .security .notary .contractualClause = .ordinaryDeposit ∧
    route .book2016 .otherMovable .notary .contractualClause = .noBasisHere := by decide

theorem finality :
    trace 1 .held [(1,.creditorAsks),(1,.payCreditor),(2,.debtorAsks)] = none ∧
    trace 1 .held [(1,.debtorAsks),(1,.refundDebtor),(2,.payCreditor)] = none ∧
    trace 1 .held [(2,.debtorAsks),(1,.refundDebtor)] = none := by decide

end Obligations.Audit.BookLodgeTrace
