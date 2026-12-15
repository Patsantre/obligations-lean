import Audit.BookJointFieldsCatalog
import Audit.BookJointAmountsCheck
namespace Obligations.Audit.BookJointFields
open BookFill BookFill.Identity
open Consistency Composition Paragraphs ParagraphSources RegistryIdentity BookReadings BookChronology
open BookSuretyPayment
variable {Id Party I : Type} [DecidableEq Id] [DecidableEq Party] {r : Profile}
variable (d : Case Id Party r)
local notation "D" => rest d.terms d.rows
local notation "R" => refsAt (location d.p d.cut d.day D)
local notation "W" => whole d.p d.out d.a d.b d.other d.cut d.day d.amount D
local notation "F" => BookColumns.book R W
local notation "AssessD" => fun xs => assess (stamp d.cut d.day xs) r
set_option maxHeartbeats 1500000
local notation "U" => index R (paragraph Tag.suit,())
local notation "M" => registry R (BookColumns.plan R W) (domain (histories d.cut d.day) r)
local notation "L" => fun xs => lo d.amount (summaryOf d.out d.cut d.day xs)

open BookCoherence
local notation "PlanD" => BookColumns.plan R W
local notation "ScopeD" => histories d.cut d.day

variable {T : Type} (mark : Assessment (Lawsuits Id Party) Unit → (BookSuretyPayment.Key ⊕ d.X) → T)
local notation "Upper" => fun xs => hi d.amount (summaryOf d.out d.cut d.day xs)
local notation "B" => stamp d.cut d.day

set_option maxRecDepth 8192
set_option maxHeartbeats 3000000
local notation "Sol" => BookGround.fits R PlanD mark r ScopeD
local notation "KeyD" => BookSuretyPayment.Key ⊕ d.X
local notation "Req" => Subtype (@histories Id Party d.cut d.day) × (Paragraph × Unit)
local notation "FullW" => World R PlanD T

open BookJointAmounts BookJointChoice SuretyConsistency
variable {A J H S E : Type} [DecidableEq A]

def scan (us : List E) (key : H → FilingBounds) (source : J → List H)
    (build : E → Nat → S) (rule : J → List S → List (Content A)) (js : List J) :=
  us.any fun u => (tables (BookJointAmounts.distinct ((js.bind source).map key))).any fun t =>
    decide (solve (js.map fun j => rule j ((source j).map fun h => build u (t (key h)))) ≠ [])

theorem mapOn {X Y : Type} (xs : List X) (f g : X → Y)
    (agree : ∀ x ∈ xs, f x = g x) : xs.map f = xs.map g := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    rw [List.map_cons,List.map_cons,agree x (.head _),ih (fun y b => agree y (.tail _ b))]

variable (us : List (Extras d))
  (source : J → List (Lawsuits Id Party))
  (rule : J → List (Snapshot d) → List (Content A))

theorem transfer {a b : List (List (Content A))} (h : solve b ≠ []) (eq : a = b) :
    solve a ≠ [] := eq.symm ▸ h

theorem finiteScan (catalog : ∀ u, u ∈ us ↔ attainable d (byDocket d) u) (js : List J) :
    scan us (bounds d) source (assemble d) rule js = true ↔
      ∃ w, BookGround.fits R PlanD (byDocket d) r ScopeD w ∧
        passes R PlanD (demand d (byDocket d) source rule) js w := by
  simp only [scan,List.any_eq_true,decide_eq_true_eq]
  let xs := BookJointAmounts.distinct ((js.bind source).map (bounds d))
  have mem (j) (a : j ∈ js) (h) (b : h ∈ source j) : bounds d h ∈ xs :=
    (kept ..).mpr (List.mem_map.mpr ⟨h,bind_mem.mpr ⟨j,a,b⟩,rfl⟩)
  constructor
  · rintro ⟨u,mu,t,mt,yes⟩
    obtain ⟨w,ok,eq⟩ := (product105 d (byDocket d) u _).mpr
      ⟨(catalog u).mp mu,BookJointAmounts.complete d t⟩
    refine ⟨w,ok,?_⟩
    unfold passes demand
    refine transfer yes ?_
    apply mapOn
    intro j a
    apply congrArg (rule j)
    apply mapOn
    intro h b
    rw [eq,BookJointAmounts.fill,if_pos (admissible _ _ mt _ (mem j a h b))]
  rintro ⟨w,ok,yes⟩
  obtain ⟨m,pr,eq⟩ := projection d (byDocket d) w ok
  have good (x) (b : x ∈ xs) : factor d m x ∈ values x := by
    obtain ⟨h,_,rfl⟩ := List.mem_map.mp ((kept ..).mp b)
    rw [recover d m pr]
    exact ((printed d m).mp pr).1 _
  obtain ⟨t,mt,hit⟩ := enumerate xs _ good
  refine ⟨_,(catalog _).mpr ⟨w,ok,rfl⟩,t,mt,?_⟩
  unfold passes demand at yes
  refine transfer yes ?_
  apply mapOn
  intro j a
  apply congrArg (rule j)
  apply mapOn
  intro h b
  rw [eq,hit _ (mem j a h b),recover d m pr]

theorem scan105 (catalog : ∀ u, u ∈ us ↔ attainable d (byDocket d) u) :
    compatible R PlanD (byDocket d) r ScopeD (demand d (byDocket d) source rule) ↔
      ∀ js, scan us (bounds d) source (assemble d) rule js = true := by
  rw [fields105]
  exact forall_congr' fun js => (finiteScan d us source rule catalog js).symm

end Obligations.Audit.BookJointFields
