import Audit.BookOrderMixedSetoff
namespace Obligations.Audit.BookFill.Sales.Timed.OrderAudit.Timeline.Mixed
open Consistency Composition BookReadings BookChronology Identity Events Surety Origin
variable {P I J : Type} [DecidableEq P]
set_option maxRecDepth 8192
set_option maxHeartbeats 850000

open PaymentSetoffHistory
variable {a : Archive P} {rows : List (Notice String)}
variable (ds : I → Draft a rows) (policy : Policy P) (vs : I → Input P)
  (edge : I → I → Bool) (rules : J → Constraint)
local notation "K" => keyOf vs (reference ∘ vs)

def fits (r : Relation) :=
  ∃ ok : explains ds K (restrict r), chronological r ∧
    (∀ j, (rules j).run r = true) ∧
    JointlyRealizable (Fixed.shared (chosen ds K (restrict r) ok) policy (fun i l => edge i l = true))

def ask (rules : J → Constraint) (e : Edge) (b : Bool) : Option J → Constraint
  | none => ⟨[e],fun r => decide (r e = b),by
      intro f g same
      simp only [same e (.head _)]⟩
  | some j => rules j

theorem ask_exact (e : Edge) (b : Bool) :
    joint105 ds policy vs edge (ask rules e b) ↔ ∃ r, fits ds policy vs edge rules r ∧ r e = b := by
  constructor
  · rintro ⟨r,h,c,all,w⟩
    exact ⟨r,⟨h,c,fun j => all (some j),w⟩,of_decide_eq_true (all none)⟩
  rintro ⟨r,⟨h,c,all,w⟩,eq⟩
  refine ⟨r,h,c,?_,w⟩
  rintro (_|j)
  · exact decide_eq_true eq
  exact all j

variable (ids : List I) (js : List J) (d : Offset)
def outcomes (db : Journal String P) (log : List (Notice String)) (vs : I → Input P)
    (edge : I → I → Bool) (rules : J → Constraint) (ids : List I) (js : List J) (d : Offset) :=
  if ready db log vs ids then
    some (([false,true].filter fun b =>
      (audit db log vs edge (ask rules d.comparisonKey b) ids (none :: js.map some)).getD false).map
      fun b => d.result (fun _ => b))
  else none

theorem outcomes105 (h : filed ds policy vs) (ci : ∀ i, i ∈ ids) (cj : ∀ j, j ∈ js)
    (y : Except PaymentAllocation.Unresolved PaymentSetoffHistory.Balances) :
    y ∈ (outcomes a.journal rows vs edge rules ids js d).getD [] ↔
      ∃ r, fits ds policy vs edge rules r ∧ d.result r = y := by
  have full : ∀ j : Option J, j ∈ none :: js.map some := by
    rintro (_|j)
    · exact .head _
    exact .tail _ (List.mem_map_of_mem some (cj j))
  have ok : ready a.journal rows vs ids = true := by simp [ready,read_filed ds policy vs h]
  have pass (b) : (audit a.journal rows vs edge (ask rules d.comparisonKey b) ids
      (none :: js.map some)).getD false = true ↔
      ∃ r, fits ds policy vs edge rules r ∧ r d.comparisonKey = b := by
    rw [← ask_exact,← finite105 _ _ _ _ _ h _ _ ci full]
    cases audit a.journal rows vs edge (ask rules d.comparisonKey b) ids (none :: js.map some) <;> simp
  simp only [outcomes,ok,if_true,Option.getD,List.mem_map,List.mem_filter]
  constructor
  · rintro ⟨b,⟨_,yes⟩,rfl⟩
    obtain ⟨r,fit,same⟩ := (pass b).mp yes
    exact ⟨r,fit,by simp [Offset.result,same]⟩
  rintro ⟨r,fit,rfl⟩
  exact ⟨r d.comparisonKey,⟨by cases r d.comparisonKey <;> simp,(pass _).mpr ⟨r,fit,rfl⟩⟩,rfl⟩

theorem determined105 (h : filed ds policy vs) (ci : ∀ i, i ∈ ids) (cj : ∀ j, j ∈ js)
    (b : PaymentSetoffHistory.Balances) :
    (let ys := (outcomes a.journal rows vs edge rules ids js d).getD []
     .ok b ∈ ys ∧ ∀ y ∈ ys, y = .ok b) ↔
      joint105 ds policy vs edge rules ∧ d.accounted b ∧
        ∀ r, fits ds policy vs edge rules r → d.result r = .ok b := by
  dsimp only
  constructor
  · rintro ⟨hit,all⟩
    obtain ⟨r,fit,eq⟩ := (outcomes105 _ _ _ _ _ _ _ _ h ci cj _).mp hit
    obtain ⟨ok,c,test,valid⟩ := fit
    refine ⟨⟨r,ok,c,test,valid⟩,no_double_count _ _ _ _ _ _ b eq,?_⟩
    exact fun f good => all _ ((outcomes105 _ _ _ _ _ _ _ _ h ci cj _).mpr ⟨f,good,rfl⟩)
  rintro ⟨⟨r,ok,c,test,valid⟩,_,all⟩
  have fit : fits ds policy vs edge rules r := ⟨ok,c,test,valid⟩
  refine ⟨(outcomes105 _ _ _ _ _ _ _ _ h ci cj _).mpr ⟨r,fit,all r fit⟩,?_⟩
  intro y hit
  obtain ⟨f,good,rfl⟩ := (outcomes105 _ _ _ _ _ _ _ _ h ci cj _).mp hit
  exact all f good

end Obligations.Audit.BookFill.Sales.Timed.OrderAudit.Timeline.Mixed
