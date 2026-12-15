import Audit.BookDeriveFinite
namespace Obligations.Audit.BookDerive
open Consistency Composition Paragraphs ParagraphFields RegistryIdentity BookReadings
open IndependentGuarantee.BeneficiaryLiability
set_option maxRecDepth 8192
set_option maxHeartbeats 1500000
open BookEnumerate

def bits : Domain Bool := ⟨[false,true],by intro x; cases x <;> simp⟩

def bit (n : Nat) (i : Bool) := if i then n / 2 % 2 else n % 2
def testStandards (p s m : Nat) : Nat :=
  let h : ProperPerformanceConsistency.History Bool Bool Unit :=
    ⟨⟨fun i r => bit (if i then p/4 else p) r = 1,
      fun i r => bit (if i then s/4 else s) r = 1,fun _ r => bit m r = 1⟩,()⟩
  let f := finiteStandards h bits bits (fun _ _ => by dsimp [h]; infer_instance)
    (fun _ _ => by dsimp [h]; infer_instance) (fun _ => by dsimp [h]; infer_instance)
  match (runOne ⟨.performance,0⟩ ⟨Bool,Bool,Unit,PUnit.unit⟩ ⟨h,⟨0,0⟩,⟨0,0⟩,()⟩ f :
      Option ProperPerformanceConsistency.Verdict) with
  | some ProperPerformanceConsistency.Verdict.proper => 1
  | some ProperPerformanceConsistency.Verdict.improper => 2
  | some ProperPerformanceConsistency.Verdict.undetermined => 3
  | none => 0

def sourceIndex : PartialPerformance.Source → Nat
  | .statute => 0
  | .otherLegalAct => 1
  | .terms => 2
  | .custom => 3
  | .nature => 4

def testOffer (due paid mask b c : Nat) : Nat :=
  let h : PartialPerformanceConsistency.History :=
    ⟨⟨b = 1,c = 1,fun s _ => mask / 2 ^ sourceIndex s % 2 = 1⟩,⟨due,paid⟩⟩
  let f : OfferFacts h := ⟨decEq b 1,decEq c 1,fun s => decEq (mask / 2 ^ sourceIndex s % 2) 1⟩
  match (runOne ⟨.notion,1⟩ PUnit.unit ⟨h,⟨0,0⟩,⟨0,0⟩,()⟩ f : Option PartialPerformanceConsistency.Outcome) with
  | some PartialPerformanceConsistency.Outcome.outside311 => 1
  | some PartialPerformanceConsistency.Outcome.refusalAllowed => 2
  | some PartialPerformanceConsistency.Outcome.acceptanceRequired => 3
  | none => 0

open ChoiceOfPerformance
def testChoice (h : Holder) (i : Initiative) (s : ChoiceStage Nat) (n : Nat) : Nat :=
  let d : ChoiceConsistency.Declaration Nat :=
    ⟨⟨fun k => k < 2,⟨0,1,by decide,by decide,by decide⟩,h⟩,s,i,n⟩
  let f : available d := inferInstanceAs (Decidable (n < 2))
  match (runOne ⟨.notion,3⟩ ⟨Nat,PUnit.unit⟩ ⟨d,⟨0,0⟩,⟨0,0⟩,()⟩ f : Option (Option Nat)) with
  | some (some x) => x+2
  | some none => 1
  | none => 0

theorem primary_case : testStandards 5 10 1 = 1 := rfl
theorem gap_case : testStandards 1 0 1 = 3 := rfl
theorem breach_case : testStandards 1 0 0 = 2 := rfl
theorem permitted_case : testOffer 4 3 16 0 0 = 3 := rfl
theorem fixed_case : testChoice .debtor .creditorDemands (.fixed 0) 1 = 2 := rfl

end Obligations.Audit.BookDerive
