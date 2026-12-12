import Audit.SettlementPool
import Audit.SettlementSecurityTests

namespace Obligations.Audit.SettlementPoolTests
open Consistency Composition SettlementPool SettlementBook MultipleSureties
open SettlementSecurityTests (day7 day8)
open SettlementDocuments (Numbers)

def ids : Numbers := ⟨[],[],[],[100]⟩
def later : Numbers := ⟨[],[],[],[100,101]⟩

def contracts : Bool → Cover Nat String
  | false => ⟨day7.history.file.terms,{},none,⟨10,10,10,0⟩⟩
  | true => ⟨{day7.history.file.terms with id := 8, surety := "второй",totalPaymentLimit := some 100},
      {},none,⟨60,60,60,0⟩⟩

def roster : Roster [false,true] := by intro i; cases i <;> rfl
def small : Entry Bool := ⟨false,20,10⟩
def large : Entry Bool := ⟨true,21,60⟩
def reuse : Entry Bool := ⟨true,100,40⟩
def run (ps : List (Entry Bool)) :=
  execute day7 ids ps contracts [false,true] (fun _ => 0)

def figures (ps : List (Entry Bool)) :=
  (run ps).map fun rs => (paid rs false,paid rs true,total Row.extra rs,left 60 rs)

set_option maxRecDepth 8192 in
theorem casesChecked :
    figures [large,small] = some (10,50,10,0) ∧
    figures [small,large] = some (0,60,10,0) ∧
    figures [small,large,small] = some (10,50,10,0) ∧
    figures [⟨true,21,50⟩,small] = some (10,50,0,0) ∧
    figures [⟨true,21,30⟩,small] = some (10,30,0,20) ∧
    figures [reuse] = none ∧
    figures [⟨true,20,10⟩,small] = none ∧
    figures [⟨false,20,11⟩,small] = none ∧
    figures [⟨false,11,10⟩,⟨true,12,10⟩] = some (10,10,0,40) :=
  ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩

theorem numbering :
    SettlementDocuments.check day7 ids [small] = true ∧
    SettlementDocuments.check day8 ids [small] = false ∧
    SettlementDocuments.check day8 later [small] = true ∧
    SettlementDocuments.check day8 ⟨[],[],[],[100,100]⟩ [small] = false ∧
    SettlementDocuments.check day7 ids [⟨true,101,60⟩] = true ∧
    SettlementDocuments.check day8 later [⟨true,101,60⟩] = false ∧
    SettlementDocuments.checked day7 ⟨[],[],[],[2]⟩ SettlementSecurityTests.rows
      (SettlementSecurityTests.data 10) SettlementBookTests.all (SettlementSecurityTests.sums 7)
      .filing = false :=
  ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩

theorem noReuse :
    ¬ ∃ loan rs, Joint day7 ids [reuse] contracts (fun _ => 0) loan rs := by
  rintro ⟨loan,rs,h⟩
  have yes := (SettlementPool.exact day7 ids [reuse] contracts _ (fun _ => 0) roster rs).mpr ⟨loan,h⟩
  change run [reuse] = some rs at yes
  have no := casesChecked.2.2.2.2.2.1
  unfold figures at no
  rw [yes] at no
  contradiction

set_option maxRecDepth 8192 in
theorem incompatible :
    let ps := [large,small]
    let k := fun _ : Bool => 0
    ∃ loan rs, Joint day7 ids ps contracts k loan rs ∧
      ¬ ∃ o, Witness (SettlementBook.model (records contracts) [false,true] ps (choices contracts k))
        (SettlementSecurity.date day7) o ∧ ∀ i, (o i).1 .credited = some (paid rs i) := by
  intro ps k
  have found : (run ps).isSome = true := rfl
  cases h : run ps with
  | none => rw [h] at found; contradiction
  | some rs =>
    obtain ⟨loan,w⟩ := (SettlementPool.exact day7 ids ps contracts _ k roster rs).mp h
    refine ⟨loan,rs,w,?_⟩
    rw [comparison day7 ids ps contracts _ k roster loan rs w]
    have actual : SettlementSecurity.journal day7 = .ok loan.entries :=
      (PaymentSuretyReplay.replay_iff_trace ..).mpr w.2.1.1.1
    have replay : SettlementSecurity.journal day7 = .ok [⟨⟨7,⟨40,0⟩⟩,0⟩] := rfl
    rw [Except.ok.inj (actual.symm.trans replay)]
    change ¬ (70 : Nat) ≤ 60
    decide

end Obligations.Audit.SettlementPoolTests
