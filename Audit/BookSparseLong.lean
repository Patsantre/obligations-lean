import Audit.BookSparseDocumentsTest
namespace Obligations.Audit.BookFill.Sparse
open Consistency Composition Paragraphs ParagraphSources RegistryIdentity BookReadings
open Identity Versions ParagraphFields
set_option maxHeartbeats 800000
variable {I K : Type} {V : K → Type}

namespace Payments
open BookChronology SuretyConsistency Intake.OriginTrace Intake.OriginTrace.Capital
open Surety (PaymentSplit)
variable {T : Type}

namespace Long
variable (n : Nat)
def last := 2*n+1
def part (i : Nat) : Episode Nat :=
  let lo := if last n ≤ i then 8 else 0
  let width := if i = 0 ∨ last n ≤ i then 2 else 10
  ⟨⟨⟨⟨20,100,40⟩,⟨9,0⟩,⟨9,0⟩,()⟩,⟨⟨20,lo,lo,width⟩,⟨12,(i+1)/2⟩,⟨13,(i+1)/2⟩,()⟩,some 20⟩,
    (fun k => match k with | .surviving => i/2 | _ => 0),
    by change 40 ≤ 100; decide,Nat.le_refl _⟩
variable (ix : I → Nat)
local notation "E" => part n ∘ ix

theorem adjacent (a b : I) (h : edge E a b) :
    ix a ≤ ix b + 1 ∧ ix b ≤ ix a + 1 := by
  rcases h with e|e
  · change ix a / 2 = ix b / 2 at e
    omega
  have t : (ix a + 1)/2 = (ix b + 1)/2 := congrArg (fun q : Request => q.cut.withinDay) e
  omega

theorem step (a b : I) (next : ix b = ix a + 1) (stop : ix b ≤ last n) :
    edge E a b := by
  by_cases same : ix a / 2 = ix b / 2
  · exact .inl same
  right
  have t : (ix a + 1)/2 = (ix b + 1)/2 := by omega
  have bound : ix b < last n := by unfold last at *; omega
  simp only [Function.comp_apply,part,if_neg (show ¬last n ≤ ix a by omega),
    if_neg (show ¬last n ≤ ix b by omega),if_neg (show ¬(ix a = 0 ∨ last n ≤ ix a) by omega),
    if_neg (show ¬(ix b = 0 ∨ last n ≤ ix b) by omega),t]

theorem connected (cover : ∀ i, i ≤ last n → ∃ j, ix j = i)
    (a : I) (start : ix a = 0) (m : Nat) (stop : m ≤ last n) :
    ∃ b, ix b = m ∧ Joined (edge E) a b := by
  induction m with
  | zero => exact ⟨a,start,.self _⟩
  | succ m ih =>
    obtain ⟨i,e,p⟩ := ih (by omega)
    obtain ⟨j,f⟩ := cover _ stop
    exact ⟨j,f,.step p (.direct (step n ix i j (by omega) (by omega)))⟩

theorem obstruction (cover : ∀ i, i ≤ last n → ∃ j, ix j = i) :
    ¬criterion E := by
  intro good
  obtain ⟨a,s⟩ := cover 0 (Nat.zero_le _)
  obtain ⟨b,t,path⟩ := connected n ix cover a s _ (Nat.le_refl _)
  have le := good.2 b a (.reverse path)
  have pos : 0 < last n := by unfold last; omega
  simp [low,high,part,s,t,minimum,maximum,Nat.not_le.mpr pos] at le
  omega

end Long
end Payments
end Obligations.Audit.BookFill.Sparse
