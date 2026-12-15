import Audit.BookEffectiveRequests
namespace Obligations.Audit.BookEffective
open BookFill BookCoupled
open Consistency Composition Paragraphs ParagraphSources RegistryIdentity BookReadings BookChronology
open BookSuretyPayment
open Surety (Moment ConsecutivePayments PostedPayments)
variable {Id Party X : Type} {V : X → Type}
variable [DecidableEq Id] [DecidableEq Party]
variable (p : ConsecutivePayments Id Party) (out : PostedPayments Id Party)
  (a b other : Nat) (cut : Moment) (day amount : Nat)
  (terms : Terms) (r : Profile) (s : Supply Id Party V missing)
local notation "D" => rest terms s
local notation "R" => refsAt (location p cut day D)
local notation "W" => BookSuretyPayment.whole p out a b other cut day amount D
local notation "F" => BookColumns.book R W
local notation "U" => index R (paragraph Tag.suit,())
local notation "AtD" => fun xs => assess (stamp cut day xs) r
set_option maxHeartbeats 3000000
local notation "G" => works R (BookColumns.plan R W) (BookChronology.histories cut day) r
local notation "B" => fun xs n => lo amount (summaryOf out cut day xs) ≤ n ∧ n ≤ hi amount (summaryOf out cut day xs)
set_option maxRecDepth 8192
local notation "P" => BookColumns.plan R W
local notation "B₀" => stamp cut day ([] : Lawsuits Id Party)


open ParagraphFields BookCoherence
local notation "Keys" => BookSuretyPayment.Key ⊕ X
local notation "Mark" => BookBasis.docketMark (X := X) out cut day amount
local notation "Hist" => Lawsuits Id Party
local notation "At" => stamp cut day
local notation "Sig" => fun xs : Hist => Assessment.history (docket out cut day amount xs)
local notation "Inputs" => fun j xs => inputs R F ((AtD) xs) j

local notation "Rule" => BookCoupled.permits p out a b other cut day amount terms s
set_option quotPrecheck false
local notation "Valid" => (∀ u, BookChronology.histories cut day u → validAt R P u r)
local notation "Archive" => BookBasis.archive p out a b other cut day amount terms r s
local notation "Worlds" => World R P (Option SuretyConsistency.FilingBounds)

local notation "Read" => BookCoupled.read p out a b other cut day amount terms r s
local notation "Scope" => @BookChronology.histories Id Party cut day
local notation "Sheet" => fun w xs => atHistory R P (Mark) r ((At) xs) w
local notation "OK" => fun w => ∀ u, (Scope) u → ∀ i, answers R P (Mark) r u i w
local notation "Pairs" => (Keys) × Option SuretyConsistency.FilingBounds

open SuretyConsistency (FilingBounds)
local notation "Here" => fun w xs => ∀ i, answers R P (Mark) r ((At) xs) i w
local notation "One" => fun w xs j => ∃ x, (Sheet) w xs (.inr j) = some x ∧
  Witness (localAt R F j).model ((Inputs) j xs) x ∧
  extendsReport ((Read) w xs) (((W).source j).report x)

def cover (qs : List (Lawsuits Id Party)) := [] :: qs

theorem projection105 (ord : b ≤ a) (fixed : staticRows s)
    (qs : List (Hist)) (test : Hist → Full V → Prop) :
    ((Valid) ∧ ∃ w : Worlds, (OK) w ∧ ∀ xs ∈ qs, test xs ((Read) w xs)) ↔
    ((∀ xs ∈ cover qs, validAt R P ((At) xs) r) ∧
      ∃ w : Worlds, (∀ xs ∈ cover qs, (Here) w xs) ∧ ∀ xs ∈ qs, test xs ((Read) w xs)) := by
  constructor
  · rintro ⟨v,w,h,t⟩
    exact ⟨fun xs _ => v ((At) xs) rfl,w,fun xs _ => h ((At) xs) rfl,t⟩
  rintro ⟨v,w,h,t⟩
  let f := value p out a b other cut day amount terms s w
  let row := fun xs : Hist => ((Sig) xs,f ((Sig) xs))
  let ts := qs.map row
  have pass : check ts = true := by
    apply feasible ts f
    intro u mem
    obtain ⟨xs,m,rfl⟩ := List.mem_map.mp mem
    exact ⟨(recorded p out a b other cut day amount terms r s xs w (h xs (List.mem_cons_of_mem _ m))).2,rfl⟩
  have full := complete p out a b other cut day amount terms r s ord fixed w (v [] (List.mem_cons_self ..))
    (h [] (List.mem_cons_self ..)) ts pass
  refine ⟨full.1,_,full.2,?_⟩
  intro xs m
  have eq : assign ts ((Sig) xs) = f ((Sig) xs) :=
    ((check_iff ts).mp pass (row xs) (List.mem_map_of_mem row m)).2
  have hit := (recorded p out a b other cut day amount terms r s xs w (h xs (List.mem_cons_of_mem _ m))).1
  rw [read_patch,eq,← same_sheet p out a b other cut day amount terms r s w xs _ hit]
  exact t xs m

theorem amounts105 (ord : b ≤ a) (fixed : staticRows s) (qs : List (Hist × Nat)) :
    ((Valid) ∧ ∃ w : Worlds, (OK) w ∧
      ∀ t ∈ qs, (Read) w t.1 (.inl .surviving) = some t.2) ↔
    (validAt R P B₀ r ∧ (∃ w : Worlds, (Here) w []) ∧
      check (qs.map fun t => ((Sig) t.1,t.2)) = true) := by
  let row := fun t : Hist × Nat => ((Sig) t.1,t.2)
  constructor
  · rintro ⟨v,w,h,t⟩
    refine ⟨v B₀ rfl,⟨w,h B₀ rfl⟩,feasible _ (value p out a b other cut day amount terms s w) ?_⟩
    intro u mem
    obtain ⟨x,m,rfl⟩ := List.mem_map.mp mem
    obtain ⟨hit,legalN⟩ := recorded p out a b other cut day amount terms r s x.1 w (h ((At) x.1) rfl)
    have eq := Option.some.inj (hit.symm.trans (t x m))
    exact ⟨eq ▸ legalN,eq⟩
  rintro ⟨v,⟨w,h⟩,pass⟩
  have full := complete p out a b other cut day amount terms r s ord fixed w v h _ pass
  refine ⟨full.1,_,full.2,?_⟩
  intro x m
  rw [read_patch]
  exact congrArg some (((check_iff _).mp pass (row x) (List.mem_map_of_mem row m)).2)

end Obligations.Audit.BookEffective
