import Audit.BookTraceLoanEntryGap
import Audit.BookBandsDecision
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

namespace Normal
variable {I J : Type} (fs : I → Desk.Form Party Bank) (held : I → Bool)
  (atFile : J → I) (cs : J → Contract) (mode : Mode) (v : View)

theorem covered_matrix (read : J → Except Error (Report Party)) (ask : J → Report Party → Request)
    (js : List J) (cover : ∀ j, makeRow cs read ask j ∈ js.map (makeRow cs read ask)) :
    matrix cs mode read ask js = true ↔
    ∃ rs : J → Report Party, (∀ j, read j = .ok (rs j)) ∧
      compatibleClaims (fun j => key mode (cs j) (rs j))
        (fun j => ask j (rs j)) (fun j => (rs j).result) := by
  simp only [matrix,List.all_eq_true]
  constructor
  · intro pairs
    have found (j : J) := success cs mode read ask j (pairs _ (cover j) _ (cover j))
    refine ⟨fun j => (found j).choose,fun j => (found j).choose_spec,?_⟩
    intro i j
    have h := pairs _ (cover i) _ (cover j)
    rw [made cs read ask i _ (found i).choose_spec,made cs read ask j _ (found j).choose_spec,compare_exact] at h
    exact h
  simp only [List.mem_map]
  rintro ⟨rs,e,pairs⟩ _ ⟨i,_,rfl⟩ _ ⟨j,_,rfl⟩
  rw [made cs read ask i _ (e i),made cs read ask j _ (e j),compare_exact]
  exact pairs i j

theorem representative (test : (I → Cash → Nat) → Bool) (ids : List I) (js : List J)
    (allFiles : ∀ i, i ∈ ids)
    (cover : ∀ j, ∃ k ∈ js, atFile k = atFile j ∧ clean (cs k) = clean (cs j)) :
    screen fs held atFile cs mode v test ids js = true ↔
      consistent fs held atFile cs mode v (fun x => test x = true) := by
  let read (j : J) := extract (fs (atFile j)) ((clean ∘ cs) j)
  let ask (j : J) (r : Report Party) := requestList fs atFile (fun _ => suits v r) j
  let row := makeRow (clean ∘ cs) read ask
  have allRows (j) : row j ∈ js.map row := by
    obtain ⟨k,mem,a,b⟩ := cover j
    apply List.mem_map.mpr
    refine ⟨k,mem,?_⟩
    simp only [row,makeRow,read,ask,requestList,Function.comp_apply,a,b]
  rw [screen,check,testCash,Bool.and_eq_true,Bool.and_eq_true,primary105 _ _ _ allFiles,
    covered_matrix _ mode _ _ js allRows,consistent_exact,joined_exact,and_assoc]
  rfl
end Normal

end Capital
end OriginTrace
end Obligations.Audit.BookFill.Intake
