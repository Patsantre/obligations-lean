import Audit.BookFindingInvariant
import Audit.BookAnnexAuthor
namespace Obligations.Audit.BookFinding
open IndependentGuarantee.BeneficiaryLiability
set_option maxRecDepth 8192
set_option maxHeartbeats 3000000
open BookAnnex
def report (gs : List Basis) : Finding := ⟨⟨16,1⟩,gs,some 400⟩
def run (fs : List Finding) :=
  (assess file BookExpenseLink.recourse
    {dossier [] (some ⟨15,35,0⟩) 3 7 (.attributable doc) (.attributable .unjustifiedDemand)
      with findings := fs} BookBankGap.actual.cut).map fun z => (z.bankBalance,z.principalBalance)
def a := report [.unjustifiedDemand,doc]
def b := report [doc,.unjustifiedDemand]
def c := report [doc,.unjustifiedDemand,doc]

theorem recovered : run [a] = .ok (18,42) ∧ run [b] = .ok (18,42) ∧ run [c] = .ok (18,42) ∧
    run [a,b] = .ok (18,42) ∧ run [a,c] = .ok (18,42) ∧ run [c,b,a] = .ok (18,42) := by
  exact ⟨rfl,rfl,rfl,rfl,rfl,rfl⟩

theorem separate :
    run [a,report [doc]] = .error .conflictingEvidence ∧
    run [a,{a with payableAnyway := some 401}] = .error .conflictingEvidence ∧
    run [a,{a with payableAnyway := none}] = .error .conflictingEvidence ∧
    run [] = .error .findingUnknown ∧
    run [report []] = .ok (0,0) := by
  exact ⟨rfl,rfl,rfl,rfl,rfl⟩

theorem cut :
    run [a,{report [doc] with knownAt := ⟨20,1⟩}] = .ok (18,42) ∧
    run [a,{report [doc] with knownAt := ⟨17,1⟩}] = .ok (18,35) ∧
    run [report [doc],a,{b with knownAt := ⟨17,1⟩}] = .ok (18,42) := by
  exact ⟨rfl,rfl,rfl⟩

end Obligations.Audit.BookFinding
