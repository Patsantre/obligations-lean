import Audit.RedressReview
import Audit.RedressInclusiveTests
namespace Obligations.Audit.RedressRosterTests
open IndependentGuarantee Variation GuarantorLiability PacketCoverTests RedressTests CapitalLedgerTests
def future := {b with main := {b.main with sent := ⟨29,0⟩,delivery := .received ⟨30,0⟩}}
def history : Presentation.Corrections String String :=
  ⟨"Г","Б",[⟨b,⟨25,3⟩,[],some true⟩],[],some true⟩
def revised := {capped with
  caseData := {capped.caseData with filings := some [a,future], corrections := [history]}}
def unknown := {facts with reservedForOthers := none}
example : revised.caseData.filing "Г" "Б" (some (.atMoment seen)) = .ok b := by rfl
open RedressReplayTests RedressInclusiveTests

theorem corrected :
    evaluate revised unknown = .error .otherClaims ∧
    evaluate revised {facts with reservedForOthers := some 0} = .ok (award 75) ∧
    RedressRoster.read revised.caseData "Г" seen = some ["Т","Б"] ∧
    RedressRoster.check revised.caseData "Г" seen [true,false] fileFor = true :=
  ⟨rfl,rfl,rfl,rfl⟩

def roster (c : Case String String) := RedressRoster.read c "Г" seen

theorem dates :
    roster {revised.caseData with corrections := []} = some ["Т"] ∧
    RedressRoster.read revised.caseData "Г" ⟨20,17⟩ = some ["Т"] ∧
    RedressRoster.read revised.caseData "Г" ⟨20,18⟩ = some ["Т","Б"] ∧
    RedressRoster.read revised.caseData "Г" ⟨29,0⟩ = some ["Т","Б"] ∧
    roster {capped.caseData with filings := some [a,{b with main := {b.main with guarantee := "Д"}}]} =
      some ["Т"] := ⟨rfl,rfl,rfl,rfl,rfl⟩

theorem invalid :
    roster {capped.caseData with filings := none} = none ∧
    roster {capped.caseData with filings := some []} = some [] ∧
    roster {capped.caseData with filings := some [a,a]} = none ∧
    roster {revised.caseData with corrections := [history,history]} = none ∧
    roster {revised.caseData with filings := some [a]} = none ∧
    roster {revised.caseData with filings := some [a,b]} = none :=
  ⟨rfl,rfl,rfl,rfl,rfl,rfl⟩

def review (ids : List Bool) (p := fileFor) (e := data) :=
  RedressReview.check (partialFile 100115) seen 100115 common ids p e due

def reused (i : Bool) := {data i with losses := facts.losses}
def later (i : Bool) :=
  if i then {data i with
    losses := (data i).losses ++
      facts.losses.map (fun (x : String × GuarantorLiability.Loss String) => (x.1,{x.2 with incurred := ⟨27,0⟩}))}
  else data i

theorem incomplete :
    (match run false 0 with
     | .ok out => RedressInclusive.check 100115 common 99970 [false] (fun _ => out) (fun _ => some 0)
     | .error _ => false) = true ∧
    review [false] = false ∧ review [false,true] = true ∧ review [true,false] = true ∧
    review [true,true,false] = false ∧ review [false,true] (fun _ => proc) = false ∧
    review [false,true] fileFor reused = false ∧ review [false,true] fileFor later = true :=
  ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩

theorem verified (ample : Bool) :
    RedressReview.Solution (partialFile (limit ample)) seen (snapshot (limit ample))
      (limit ample) common [false,true] fileFor data (fun _ => rates) due ↔ ample = true := by
  rw [← RedressReview.exact _ _ _ _ _ _ _ _ _ _ (fun i _ => RedressInclusiveTests.prepared ample i)
    (fun _ _ => ⟨fun _ => ⟨rfl,rfl⟩,fun _ => rfl⟩)]
  cases ample
  · change false = true ↔ false = true
    exact Iff.rfl
  · change true = true ↔ true = true
    exact Iff.rfl

end Obligations.Audit.RedressRosterTests
