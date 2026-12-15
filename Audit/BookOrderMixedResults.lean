import Audit.BookOrderMixedSpectrum
import Audit.BookOrderMixedLedger
namespace Obligations.Audit.BookFill.Sales.Timed.OrderAudit.Timeline.Mixed
open Consistency Composition BookReadings BookChronology Identity Events Surety Origin
variable {P I J : Type} [DecidableEq P]
set_option maxRecDepth 8192
set_option maxHeartbeats 850000

variable {a : Archive P} {rows : List (Notice String)} {X : Type}
variable (ds : I → Draft a rows) (policy : Policy P) (vs : I → Input P)
  (edge : I → I → Bool) (rules : J → Constraint) (ids : List I) (js : List J)
local notation "K" => keyOf vs (reference ∘ vs)

def results (db : Journal String P) (log : List (Notice String)) (vs : I → Input P)
    (edge : I → I → Bool) (rules : J → Constraint) (ids : List I) (js : List J) (m : Measure X) :=
  if ready db log vs ids then
    some (if mutually db log vs ids edge then
      spectrum (combine (observedAt db log vs (reference ∘ vs)) rules)
        (ids.map Sum.inl ++ js.map Sum.inr) m else [])
  else none

theorem results105 (h : filed ds policy vs) (ci : ∀ i, i ∈ ids) (cj : ∀ j, j ∈ js)
    (m : Measure X) (y : X) :
    y ∈ (results a.journal rows vs edge rules ids js m).getD [] ↔
      ∃ r, fits ds policy vs edge rules r ∧ m.value r = y := by
  have available : ready a.journal rows vs ids = true := by
    simp [ready,read_filed ds policy vs h]
  have eq : observedAt a.journal rows vs (reference ∘ vs) = observations ds K := by
    funext i
    simp only [observedAt,details,readAt,read_filed ds policy vs h,observed,Option.getD,
      observations,observe,(h i).2.2.2.2.2.1]
  have full : ∀ x : I ⊕ J, x ∈ ids.map Sum.inl ++ js.map Sum.inr := by
    rintro (i|j)
    · exact List.mem_append_of_mem_left _ (List.mem_map_of_mem _ (ci i))
    exact List.mem_append_of_mem_right _ (List.mem_map_of_mem _ (cj j))
  simp only [results,available,if_true,Option.getD,eq]
  constructor
  · intro yes
    split at yes
    · rename_i good
      obtain ⟨r,c,all,hit⟩ := (spectrum_exact ..).mp yes
      have ok : explains ds K (restrict r) := fun i =>
        (posting_exact ..).mp (all (.inl i) (full _))
      refine ⟨r,⟨ok,c,fun j => all (.inr j) (full _),?_⟩,hit⟩
      rw [Fixed.shared105,computed]
      exact (mutually_exact _ _ _ _ _ h ci).mp good
    cases yes
  rintro ⟨r,⟨ok,c,all,w⟩,hit⟩
  rw [Fixed.shared105,computed] at w
  rw [if_pos ((mutually_exact _ _ _ _ _ h ci).mpr w),spectrum_exact]
  refine ⟨r,c,?_,hit⟩
  rintro (i|j) _
  · exact (posting_exact ..).mpr (ok i)
  exact all j

namespace Chain
inductive Reading where
  | conflictingEntries
  | unresolved (reason : PaymentAllocation.Unresolved)
  | settled (t : State)
  deriving DecidableEq

def readBook (xs : List Entry) (s : State) : Measure Reading where
  reads := pairs xs
  value := fun r => if clean xs then
    match book s (sort r xs) with
    | .error e => .unresolved e
    | .ok t => .settled t
    else .conflictingEntries
  stable := by
    intro f g h
    have eq := sort_local f g xs (fun x m y n => h _ ((Composition.member_bind ..).mpr
      ⟨x,m,List.mem_map_of_mem (fun z => (key x,key z)) n⟩))
    simp only [eq]

variable (xs : List Entry) (s : State)
local notation "Y" => Option.getD (results (Archive.journal a) rows vs edge rules ids js (readBook xs s)) []

theorem settled105 (h : filed ds policy vs) (ci : ∀ i, i ∈ ids) (cj : ∀ j, j ∈ js) (t : State) :
    Reading.settled t ∈ Y ↔
      ∃ r, fits ds policy vs edge rules r ∧ reflects xs s (fun v => decide (v = t)) r := by
  rw [results105 ds policy vs edge rules ids js h ci cj]
  apply exists_congr
  intro r
  apply and_congr_right
  intro fit
  obtain ⟨_,ok,_⟩ := fit
  rw [← review_exact _ _ _ ok]
  cases e : book s (sort r xs) <;> cases a : clean xs <;> simp [readBook,review,e,a]

theorem unresolved105 (h : filed ds policy vs) (ci : ∀ i, i ∈ ids) (cj : ∀ j, j ∈ js)
    (reason : PaymentAllocation.Unresolved) :
    Reading.unresolved reason ∈ Y ↔ clean xs = true ∧
      ∃ r, fits ds policy vs edge rules r ∧ book s (sort r xs) = .error reason := by
  rw [results105 ds policy vs edge rules ids js h ci cj]
  cases a : clean xs
  · simp [readBook,a]
  simp only [true_and]
  apply exists_congr
  intro r
  cases e : book s (sort r xs) <;> simp [readBook,a,e]

theorem empty105 (h : filed ds policy vs) (ci : ∀ i, i ∈ ids) (cj : ∀ j, j ∈ js) :
    Y = [] ↔ ¬ joint105 ds policy vs edge rules := by
  constructor
  · rintro emp ⟨r,ok,c,all,w⟩
    have hit := (results105 ds policy vs edge rules ids js h ci cj (readBook xs s) _).mpr
      ⟨r,⟨ok,c,all,w⟩,rfl⟩
    rw [emp] at hit
    cases hit
  intro no
  cases e : Y with
  | nil => rfl
  | cons y ys =>
    have hit : y ∈ Y := by rw [e]; exact .head _
    obtain ⟨r,⟨ok,c,all,w⟩,_⟩ := (results105 ds policy vs edge rules ids js h ci cj _ _).mp hit
    exact (no ⟨r,ok,c,all,w⟩).elim
end Chain

end Obligations.Audit.BookFill.Sales.Timed.OrderAudit.Timeline.Mixed
