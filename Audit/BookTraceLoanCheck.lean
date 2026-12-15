import Audit.BookTraceLoanPairs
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

variable {I J : Type} (fs : I → Desk.Form Party Bank) (held : I → Bool)
  (atFile : J → I) (cs : J → Contract) (mode : Mode) (v : View)

variable (read : J → Except Error (Report Party)) (ask : J → Report Party → Request)

def makeRow (j : J) : Option (Line Party) :=
  match read j with
  | .error _ => none
  | .ok r => some ⟨r,cs j,ask j r⟩

def matrix (js : List J) :=
  let rows := js.map (makeRow cs read ask)
  rows.all (fun a => rows.all (compareRows mode a))

theorem made (i : J) (r : Report Party) (h : read i = .ok r) :
    makeRow cs read ask i = some ⟨r,cs i,ask i r⟩ := by rw [makeRow,h]

theorem success (i : J) (h : compareRows mode (makeRow cs read ask i) (makeRow cs read ask i) = true) :
    ∃ r, read i = .ok r := by
  cases e : read i with
  | ok r => exact ⟨r,rfl⟩
  | error err =>
    have bad : makeRow cs read ask i = none := by rw [makeRow,e]
    rw [bad] at h
    contradiction

theorem matrix_exact (js : List J) (allClaims : ∀ j, j ∈ js) :
    matrix cs mode read ask js = true ↔
    ∃ rs : J → Report Party, (∀ j, read j = .ok (rs j)) ∧
      compatibleClaims (fun j => key mode (cs j) (rs j))
        (fun j => ask j (rs j)) (fun j => (rs j).result) := by
  simp only [matrix,List.all_eq_true,List.mem_map]
  constructor
  · intro pairs
    have found (j : J) := success cs mode read ask j
      (pairs _ ⟨j,allClaims j,rfl⟩ _ ⟨j,allClaims j,rfl⟩)
    refine ⟨fun j => (found j).choose,fun j => (found j).choose_spec,?_⟩
    intro i j
    have h := pairs _ ⟨i,allClaims i,rfl⟩ _ ⟨j,allClaims j,rfl⟩
    rw [made cs read ask i _ (found i).choose_spec,made cs read ask j _ (found j).choose_spec,compare_exact] at h
    exact h
  rintro ⟨rs,e,pairs⟩ _ ⟨i,_,rfl⟩ _ ⟨j,_,rfl⟩
  rw [made cs read ask i _ (e i),made cs read ask j _ (e j),compare_exact]
  exact pairs i j

def check (test : (I → Cash → Nat) → Bool) (ids : List I) (js : List J) :=
  testCash fs held ids test &&
    matrix cs mode (fun j => extract (fs (atFile j)) (cs j))
      (fun j r => requestList fs atFile (fun _ => suits v r) j) js

theorem check_exact (test : (I → Cash → Nat) → Bool) (ids : List I) (js : List J)
    (allFiles : ∀ i, i ∈ ids) (allClaims : ∀ j, j ∈ js) :
    check fs held atFile cs mode v test ids js = true ↔
      joined fs held atFile cs mode v (fun x => test x = true) := by
  rw [check,testCash,Bool.and_eq_true,Bool.and_eq_true,primary105 _ _ _ allFiles,
    matrix_exact _ _ _ _ _ allClaims,joined_exact,and_assoc]
  rfl

end Capital
end OriginTrace
end Obligations.Audit.BookFill.Intake
