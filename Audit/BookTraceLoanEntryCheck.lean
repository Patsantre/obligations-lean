import Audit.BookTraceLoanEntryClaim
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

def consistent (C : (I → Cash → Nat) → Prop) :=
  ∃ (rs raw : J → Report Party),
    (∀ j, extract (fs (atFile j)) (clean (cs j)) = .ok (rs j)) ∧
    (∀ j, extract (fs (atFile j)) (cs j) = .ok (raw j) ∧ facts (rs j) = facts (raw j)) ∧
    detailed fs held atFile (fun j => suits v (rs j)) (fun j => key mode (cs j) (raw j))
      (fun j => (raw j).result) C

theorem same_key (c : Contract) (a b : Report Party) (h : facts a = facts b) :
    key mode (clean c) a = key mode c b := by
  have e : a.evidence = b.evidence := congrArg Prod.fst h
  have m : (fun x => x ∈ (clean c).actions) = (fun x => x ∈ c.actions) :=
    funext fun x => propext ((spec c.actions).2 x)
  cases mode <;> simp only [key,e,m]

theorem consistent_exact (C : (I → Cash → Nat) → Prop) :
    consistent fs held atFile cs mode v C ↔ joined fs held atFile (clean ∘ cs) mode v C := by
  have transfer (rs raw : J → Report Party) (same : ∀ j, facts (rs j) = facts (raw j)) :
      (fun j => key mode ((clean ∘ cs) j) (rs j)) = (fun j => key mode (cs j) (raw j)) ∧
      (fun j => (rs j).result) = (fun j => (raw j).result) :=
    ⟨funext fun j => same_key mode _ _ _ (same j),funext fun j => congrArg Prod.snd (same j)⟩
  constructor
  · rintro ⟨rs,raw,ok,h,d⟩
    obtain ⟨a,b⟩ := transfer rs raw (fun j => (h j).2)
    refine ⟨rs,ok,?_⟩
    rw [a,b]
    exact d
  rintro ⟨rs,ok,d⟩
  have get (j) : ∃ r, extract (fs (atFile j)) (cs j) = .ok r ∧ facts (rs j) = facts r := by
    have e := original_facts (cs j) (fs (atFile j))
    have hj : extract (fs (atFile j)) (clean (cs j)) = .ok (rs j) := ok j
    rw [hj] at e
    cases t : extract (fs (atFile j)) (cs j) with
    | error err => rw [t] at e; contradiction
    | ok r =>
      rw [t] at e
      exact ⟨r,rfl,Except.ok.inj e⟩
  let raw := fun j => (get j).choose
  have h (j) := (get j).choose_spec
  obtain ⟨a,b⟩ := transfer rs raw (fun j => (h j).2)
  rw [a,b] at d
  exact ⟨rs,raw,ok,h,d⟩

def screen (test : (I → Cash → Nat) → Bool) (ids : List I) (js : List J) :=
  check fs held atFile (clean ∘ cs) mode v test ids js

theorem screen_exact (test : (I → Cash → Nat) → Bool) (ids : List I) (js : List J)
    (allFiles : ∀ i, i ∈ ids) (allClaims : ∀ j, j ∈ js) :
    screen fs held atFile cs mode v test ids js = true ↔
      consistent fs held atFile cs mode v (fun x => test x = true) :=
  (check_exact _ _ _ _ _ _ _ _ _ allFiles allClaims).trans (consistent_exact ..).symm

theorem stable (rows : J → List Entry) (same : ∀ j x, x ∈ rows j ↔ x ∈ (cs j).actions)
    (test : (I → Cash → Nat) → Bool) (ids : List I) (js : List J) :
    screen fs held atFile (fun j => {cs j with actions := rows j}) mode v test ids js =
      screen fs held atFile cs mode v test ids js := by
  have e : (clean ∘ (fun j => {cs j with actions := rows j})) = clean ∘ cs := by
    funext j
    simp only [Function.comp_apply,clean,(arrange_exact _ _).mpr (same j)]
  unfold screen
  rw [e]

end Normal
end Capital
end OriginTrace
end Obligations.Audit.BookFill.Intake
