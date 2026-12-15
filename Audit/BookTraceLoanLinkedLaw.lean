import Audit.BookTraceLoanLinked
namespace Obligations.Audit.BookFill.Intake
open Consistency Composition Paragraphs ParagraphSources RegistryIdentity BookReadings BookChronology
open BookSuretyPayment
open Surety (Moment ConsecutivePayments PostedPayments)
variable {Id Party : Type} [DecidableEq Id] [DecidableEq Party]

namespace OriginTrace
open Origin Versions
variable {Bank : Type} [DecidableEq Bank] (z : Packet Party Bank)
set_option maxHeartbeats 800000
set_option maxRecDepth 8192


namespace Capital
open Surety.Deadline Surety.Lifecycle

namespace Linked
open Normal
variable {I J : Type} (fs : I → Desk.Form Party Bank) (held : I → Bool)
  (atFile : J → I) (cs : J → Contract)

def question (f : Desk.Form Party Bank) (c : Contract) :=
  requestList (fun _ : Unit => f) id (fun _ => brief f c) ()

def fits (f : Desk.Form Party Bank) (c : Contract) :=
  match extract f c with
  | .error _ => false
  | .ok r =>
    let q := question f c
    decide (floorAt q r.result ≤ ceilingAt q r.result)

def common (C : (I → Cash → Nat) → Prop) :=
  ∃ rs : J → Report Party, (∀ j, extract (fs (atFile j)) (cs j) = .ok (rs j)) ∧
    detailed fs held atFile (fun j => brief (fs (atFile j)) (cs j)) (Replay.index fs atFile cs)
      (fun j => (rs j).result) C

theorem fits_exact (f : Desk.Form Party Bank) (c : Contract) :
    fits f c = true ↔ ∃ r, extract f c = .ok r ∧
      floorAt (question f c) r.result ≤ ceilingAt (question f c) r.result := by
  cases h : extract f c <;> simp [fits,h]

theorem common_exact (C : (I → Cash → Nat) → Prop) :
    common fs held atFile cs C ↔ reconstructed fs held sarbash ∧ C (totals fs) ∧
      ∀ j, fits (fs (atFile j)) (cs j) = true := by
  unfold common
  simp only [detailed_exact]
  constructor
  · rintro ⟨rs,e,h,g,b⟩
    exact ⟨h,g,fun j => (fits_exact ..).mpr ⟨rs j,e j,b j j rfl rfl⟩⟩
  rintro ⟨h,g,all⟩
  have found j := (fits_exact ..).mp (all j)
  let rs := fun j => (found j).choose
  have e (j) : extract (fs (atFile j)) (cs j) = .ok (rs j) := (found j).choose_spec.1
  have replayed j : Replay.replay (Replay.index fs atFile cs j) = .ok (rs j).result :=
    Replay.captured _ _ _ (e j)
  refine ⟨rs,e,h,g,?_⟩
  intro i j keyEq qEq
  have eq := Except.ok.inj ((replayed i).symm.trans ((congrArg Replay.replay keyEq).trans (replayed j)))
  simp only at eq qEq ⊢
  rw [← eq,← qEq]
  exact (found i).choose_spec.2

def checkAll (test : (I → Cash → Nat) → Bool) (ids : List I) (js : List J) :=
  testCash fs held ids test && js.all fun j => fits (fs (atFile j)) (cs j)

def catalogue (test : (I → Cash → Nat) → Bool) (ids : List I) (js : List J) :=
  checkAll fs held (sourceOf atFile cs) (clean ∘ version cs) test ids (families cs js)

theorem catalogue_exact (test : (I → Cash → Nat) → Bool) (ids : List I) (js : List J)
    (allFiles : ∀ i, i ∈ ids) (allContracts : ∀ j, j ∈ js) :
    catalogue fs held atFile cs test ids js = true ↔
      common fs held (sourceOf atFile cs) (clean ∘ version cs) (fun x => test x = true) := by
  rw [catalogue,checkAll,testCash,Bool.and_eq_true,Bool.and_eq_true,primary105 _ _ _ allFiles,
    common_exact,and_assoc,List.all_eq_true]
  apply and_congr_right
  intro _
  apply and_congr_right
  intro _
  refine ⟨?_,fun h j _ => h j⟩
  intro h x
  obtain ⟨k,mem,a,b⟩ := represents atFile cs js allContracts x
  have p := h k mem
  simp only [Function.comp_apply,a,b] at p
  exact p
end Linked

end Capital
end OriginTrace
end Obligations.Audit.BookFill.Intake
