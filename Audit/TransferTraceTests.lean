import Audit.TransferCertified
import Audit.FormationTransferTests

namespace Obligations.Audit.TransferTraceTests
open TransferDelta FormationTransferTests FormationTests
open CreditMoneyRegistry (Reading)
set_option maxHeartbeats 1800000
set_option maxRecDepth 8192

def first := wire "оплата" 9 sale.seller 3
def last := wire "остаток" 10 deal.assignee 2
def a : Ticket String := ⟨first,some (.part ⟨0,3⟩)⟩
def z : Ticket String := ⟨last,some (.part ⟨3,5⟩)⟩

def sample (ws : List (Wire String)) (ts := [a,z]) : Bundle String :=
  ⟨⟨invoice,{terms with entries := {terms.entries with payments := ws}}⟩,ts⟩

def correct := sample [first,last]
def renamed : Bundle String := ⟨link,[a,z]⟩
def over := wire "остаток" 10 deal.assignee 7

theorem accepted (s : Reading) : check file s days [correct] = true := by
  cases s <;> rfl

theorem oldCounterexample (s : Reading) :
    FormationTransfer.check file s days [renamed.link] = true ∧
    check file s days [renamed] = false := by
  exact ⟨portfolio s,by cases s <;> rfl⟩

theorem coverage :
    verify days (sample [first]) = false ∧
    verify days (sample [last,first] [z,a]) = true ∧
    verify days (sample [last,first,first]) = true ∧
    verify days (sample [last,first] [a,a,z]) = false ∧
    verify days (sample [last,first] [z]) = false ∧
    verify days (sample [last,first] [a,{z with part := some (.part ⟨1,3⟩)}]) = false :=
  ⟨rfl,rfl,rfl,rfl,rfl,rfl⟩

theorem extra :
    let later := wire "добавка" 11 deal.assignee 1
    let early := wire "аванс" 2 sale.seller 1
    verify days (sample [first,last,later] [a,z,⟨later,none⟩]) = false ∧
    verify days (sample [early,first,last] [⟨early,none⟩,a,z]) = false ∧
    verify days (sample [first,last,wire "оплата" 10 sale.seller 3]) = false :=
  ⟨rfl,rfl,rfl⟩

theorem gross :
    FormationTransfer.check file .designated days [(sample [first,over]).link] = true ∧
    verify days (sample [first,over]) = false ∧
    check file .designated days [sample [first,over] [a,⟨over,z.part⟩]] = true :=
  ⟨rfl,rfl,rfl⟩

theorem substitution :
    let different := wire "остаток" 10 sale.seller 2
    FormationTransfer.check file .whole days [(sample [first,different]).link] = true ∧
    verify days (sample [first,different]) = false := ⟨rfl,rfl⟩

def untouched : Wire String :=
  ⟨"цена","без погашения",⟨9,2⟩,
    .protectedAtOther deal.assignee ⟨sale.buyer,"посредник","RUB",4,false⟩ 0⟩

theorem full (s : Reading) : certify file s days [correct] = true := by
  cases s <;> rfl

theorem individual :
    certify file .whole days [sample [first,last,first]] = true ∧
    certify file .whole days [sample [first,over] [a,⟨over,z.part⟩]] = true ∧
    certify file .designated days [renamed] = false ∧
    exclusive [a,{z with part := some (.part ⟨2,4⟩)}] = false ∧
    credited correct ⟨9,0⟩ = 3 ∧ credited correct ⟨10,0⟩ = 5 :=
  ⟨rfl,rfl,rfl,rfl,rfl,rfl⟩

theorem zero :
    certify file .designated days [sample [first,untouched,last] [a,⟨untouched,none⟩,z]] = true ∧
    verify days (sample [first,untouched,last]) = false ∧
    verify days (sample [first,untouched,last] [a,⟨untouched,some .whole⟩,z]) = false :=
  ⟨rfl,rfl,rfl⟩

end Obligations.Audit.TransferTraceTests
