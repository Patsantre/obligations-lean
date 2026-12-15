import Audit.BookTraceLoanReplay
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

namespace Replay
variable {I J : Type} (fs : I → Desk.Form Party Bank) (held : I → Bool)
  (atFile : J → I) (cs : J → Contract) (v : View)

def question (f : Desk.Form Party Bank) (r : Report Party) :=
  requestList (fun _ : Unit => f) id (fun _ => suits v r) ()

def fits (f : Desk.Form Party Bank) (c : Contract) :=
  match extract f c with
  | .error _ => false
  | .ok r =>
    let q := question v f r
    decide (floorAt q r.result ≤ ceilingAt q r.result)

def index (j : J) := capture (cs j) (fs (atFile j))

def common (C : (I → Cash → Nat) → Prop) :=
  ∃ rs : J → Report Party, (∀ j, extract (fs (atFile j)) (cs j) = .ok (rs j)) ∧
    detailed fs held atFile (fun j => suits v (rs j)) (index fs atFile cs)
      (fun j => (rs j).result) C

theorem fits_exact (f : Desk.Form Party Bank) (c : Contract) :
    fits v f c = true ↔ ∃ r, extract f c = .ok r ∧
      floorAt (question v f r) r.result ≤ ceilingAt (question v f r) r.result := by
  cases h : extract f c <;> simp [fits,h]

theorem common_exact (C : (I → Cash → Nat) → Prop) :
    common fs held atFile cs v C ↔ reconstructed fs held sarbash ∧ C (totals fs) ∧
      ∀ j, fits v (fs (atFile j)) (cs j) = true := by
  unfold common
  simp only [detailed_exact]
  constructor
  · rintro ⟨rs,e,h,g,b⟩
    exact ⟨h,g,fun j => (fits_exact ..).mpr ⟨rs j,e j,b j j rfl rfl⟩⟩
  rintro ⟨h,g,all⟩
  have found j := (fits_exact ..).mp (all j)
  let rs := fun j => (found j).choose
  have e (j) : extract (fs (atFile j)) (cs j) = .ok (rs j) := (found j).choose_spec.1
  have replayed j : replay (index fs atFile cs j) = .ok (rs j).result := captured _ _ _ (e j)
  refine ⟨rs,e,h,g,?_⟩
  intro i j keyEq qEq
  have eq := Except.ok.inj ((replayed i).symm.trans ((congrArg replay keyEq).trans (replayed j)))
  simp only at eq qEq ⊢
  rw [← eq,← qEq]
  exact (found i).choose_spec.2

def checkAll (test : (I → Cash → Nat) → Bool) (ids : List I) (js : List J) :=
  testCash fs held ids test && js.all fun j => fits v (fs (atFile j)) (cs j)

theorem check_exact (test : (I → Cash → Nat) → Bool) (ids : List I) (js : List J)
    (allFiles : ∀ i, i ∈ ids) (allClaims : ∀ j, j ∈ js) :
    checkAll fs held atFile cs v test ids js = true ↔
      common fs held atFile cs v (fun x => test x = true) := by
  rw [checkAll,testCash,Bool.and_eq_true,Bool.and_eq_true,primary105 _ _ _ allFiles,
    common_exact,and_assoc,List.all_eq_true]
  exact and_congr_right fun _ => and_congr_right fun _ =>
    ⟨fun h j => h j (allClaims j),fun h j _ => h j⟩

end Replay

end Capital
end OriginTrace
end Obligations.Audit.BookFill.Intake
