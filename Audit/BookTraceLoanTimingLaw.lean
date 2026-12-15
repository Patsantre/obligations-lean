import Audit.BookTraceLoanTiming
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

namespace Timing
open Normal
variable {I J : Type} (fs : I → Desk.Form Party Bank) (held : I → Bool)
  (atFile : J → I) (cs : J → Contract) (r : Reading)

def supported (f : Desk.Form Party Bank) (c : Contract) :=
  match extract f c with
  | .error _ => false
  | .ok _ => c.actions.all (dated c)

theorem supported_exact (f : Desk.Form Party Bank) (c : Contract) :
    supported f c = true ↔ (∃ o, extract f c = .ok o) ∧ ∀ x ∈ c.actions, dated c x = true := by
  cases h : extract f c <;> simp [supported,h,List.all_eq_true]

def common (C : (I → Cash → Nat) → Prop) :=
  (∀ j, supported (fs (atFile j)) (cs j) = true) ∧
  Linked.common fs held atFile (project r ∘ cs) C

def testOne (f : Desk.Form Party Bank) (c : Contract) :=
  supported f c && Linked.fits f (project r c)

theorem common_exact (C : (I → Cash → Nat) → Prop) :
    common fs held atFile cs r C ↔ reconstructed fs held sarbash ∧ C (totals fs) ∧
      ∀ j, testOne r (fs (atFile j)) (cs j) = true := by
  rw [common,Linked.common_exact]
  simp only [testOne,Bool.and_eq_true,Function.comp_apply]
  exact ⟨fun ⟨ok,h,c,g⟩ => ⟨h,c,fun j => ⟨ok j,g j⟩⟩,
    fun ⟨h,c,g⟩ => ⟨fun j => (g j).1,h,c,fun j => (g j).2⟩⟩

def check (test : (I → Cash → Nat) → Bool) (ids : List I) (js : List J) :=
  testCash fs held ids test && js.all fun j => testOne r (fs (atFile j)) (cs j)

theorem check_exact (test : (I → Cash → Nat) → Bool) (ids : List I) (js : List J)
    (allFiles : ∀ i, i ∈ ids) (allContracts : ∀ j, j ∈ js) :
    check fs held atFile cs r test ids js = true ↔
      common fs held atFile cs r (fun x => test x = true) := by
  rw [check,testCash,Bool.and_eq_true,Bool.and_eq_true,primary105 _ _ _ allFiles,
    common_exact,and_assoc,List.all_eq_true]
  exact and_congr_right fun _ => and_congr_right fun _ =>
    ⟨fun h j => h j (allContracts j),fun h j _ => h j⟩

def catalogue (test : (I → Cash → Nat) → Bool) (ids : List I) (js : List J) :=
  check fs held (sourceOf atFile cs) (clean ∘ version cs) r test ids (families cs js)

theorem catalogue_exact (test : (I → Cash → Nat) → Bool) (ids : List I) (js : List J)
    (allFiles : ∀ i, i ∈ ids) (allContracts : ∀ j, j ∈ js) :
    catalogue fs held atFile cs r test ids js = true ↔
      common fs held (sourceOf atFile cs) (clean ∘ version cs) r (fun x => test x = true) := by
  rw [catalogue,check,testCash,Bool.and_eq_true,Bool.and_eq_true,primary105 _ _ _ allFiles,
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
end Timing

end Capital
end OriginTrace
end Obligations.Audit.BookFill.Intake
