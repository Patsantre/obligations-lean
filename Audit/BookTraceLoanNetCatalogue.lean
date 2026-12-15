import Audit.BookTraceLoanNetLaw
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

namespace Net
open Normal
variable {I J : Type} (fs : I → Desk.Form Party Bank) (held : I → Bool)
  (atFile : J → I) (cs : J → Contract) (r : Timing.Reading)
def catalogue (test : (I → Cash → Nat) → Bool) (ids : List I) (js : List J) :=
  verify fs held (sourceOf atFile cs) (clean ∘ version cs) r test ids (families cs js)

theorem catalogue_exact (test : (I → Cash → Nat) → Bool) (ids : List I) (js : List J)
    (allFiles : ∀ i, i ∈ ids) (allContracts : ∀ j, j ∈ js) :
    catalogue fs held atFile cs r test ids js = true ↔
      exactFamily fs held (sourceOf atFile cs) (clean ∘ version cs) r (fun x => test x = true) := by
  rw [catalogue,verify,testCash,Bool.and_eq_true,Bool.and_eq_true,primary105 _ _ _ allFiles,
    family_exact,and_assoc,List.all_eq_true]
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

end Net
namespace Example.Shifted

def netGrid := Net.verify docs (fun _ => false) (fun _ : Fin 401 => ()) casesAt
  .afterLast (fun _ => true) [()] (indices 401)

theorem net_grid_exact : netGrid = true ↔ Net.exactFamily docs (fun _ => false)
    (fun _ : Fin 401 => ()) casesAt .afterLast (fun _ => True) := by
  have e := Net.verify_exact docs (fun _ => false) (fun _ : Fin 401 => ()) casesAt
    .afterLast (fun _ => true) [()] (indices 401) (by intro i; cases i; simp) (enumerated 401)
  simpa only [netGrid,eq_self] using e

end Example.Shifted

end Capital
end OriginTrace
end Obligations.Audit.BookFill.Intake
