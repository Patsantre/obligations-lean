import Audit.BookDiagnosisSample105
import Audit.BookEffectivePairs
namespace Obligations.Audit.BookDiagnosis.Filing
open BookFill
open Consistency Composition Paragraphs ParagraphSources RegistryIdentity BookReadings BookChronology
open BookSuretyPayment
open Surety (Moment ConsecutivePayments PostedPayments)
open SuretyConsistency (FilingBounds)
open BookCoherence (World answers atHistory)
open BookEffective (patch read_patch suit_patch other_patch)
variable {Id Party X : Type} {V : X → Type}
variable [DecidableEq Id] [DecidableEq Party]
variable (p : ConsecutivePayments Id Party) (out : PostedPayments Id Party)
  (a b other : Nat) (cut : Moment) (day amount : Nat)
  (terms : Terms) (r : Profile) (s : Supply Id Party V missing)
local notation "D" => rest terms s
local notation "R" => refsAt (location p cut day D)
local notation "W" => whole p out a b other cut day amount D
local notation "F" => BookColumns.book R W
local notation "P" => BookColumns.plan R W
local notation "U" => index R (paragraph Tag.suit,())
local notation "Mark" => BookBasis.docketMark (X := X) out cut day amount
local notation "Scope" => @BookChronology.histories Id Party cut day
local notation "Hist" => Lawsuits Id Party
local notation "At" => stamp cut day
local notation "Read" => BookCoupled.read p out a b other cut day amount terms r s
local notation "Sig" => fun xs : Hist => Assessment.history (docket out cut day amount xs)
local notation "Worlds" => World R P (Option FilingBounds)
local notation "Sol" => BookDiagnosis.possible R P (Mark) Scope r
local notation "Try" => trial R P (Mark) Scope
local notation "Old" => fixedSheet (T := Option FilingBounds) R W
local notation "New" => patch p out a b other cut day amount terms r s
set_option maxHeartbeats 500000
set_option maxRecDepth 8192
variable (xs ys : Lawsuits Id Party) (g : Group)

def joint (request : Hist → Nat → Prop) :=
  ∃ w : Worlds, (∀ q : Subtype Scope × (Paragraph × Unit), q.2.1 ∈ g →
      condition R P (Mark) Scope r q w) ∧
      ∀ y n, request y n → (Read) w y (.inl .surviving) = some n

def agrees (request : Hist → Nat → Prop) :=
  ∀ y n z m, request y n → request z m → (Sig) y = (Sig) z → n = m

variable (request : Lawsuits Id Party → Nat → Prop)
local notation "Joint" => joint p out a b other cut day amount terms r s g

theorem joint_iff (ord : b ≤ a) (stat : staticRows s) (inc : paragraph Tag.suit ∈ g) :
    Joint request ↔ Try (Inside.docket cut day xs) r g ∧
      (∀ y n, request y n → lo amount (summaryOf out cut day y) ≤ n ∧
        n ≤ hi amount (summaryOf out cut day y)) ∧ agrees out cut day amount request := by
  constructor
  · rintro ⟨w,h,e⟩
    refine ⟨(compact ..).mp ⟨w,h⟩ _,?_,?_⟩
    · intro y n req
      exact ((exactRange p out a b other cut day amount terms r s xs y g ord stat inc n).mp
        ⟨w,h,e y n req⟩).2
    intro y n z m hy hz same
    have eq : (Read) w y (.inl .surviving) = (Read) w z (.inl .surviving) :=
      congrArg (fun k => w ⟨.inl (.inl .surviving),some k⟩) same
    exact Option.some.inj ((e y n hy).symm.trans (eq.trans (e z m hz)))
  rintro ⟨ok,legal,same⟩
  let wanted := fun d : FilingBounds => ∃ n y, request y n ∧ (Sig) y = d
  letI decAsk : ∀ d, Decidable (wanted d) := fun _ => Classical.propDecidable _
  let f := fun d : FilingBounds => if h : wanted d then h.choose else min d.collectible d.lower
  have matchAll (y n) (req : request y n) : f ((Sig) y) = n := by
    have h : wanted ((Sig) y) := ⟨n,y,req,rfl⟩
    dsimp only [f]
    rw [dif_pos h]
    obtain ⟨z,hz,eq⟩ := h.choose_spec
    exact same z _ y n hz req eq
  have good : within out cut day amount f := by
    intro y
    dsimp only [f]
    split
    · next h =>
      obtain ⟨z,hz,eq⟩ := h.choose_spec
      have hz' : BookEffective.legal ((Sig) z) h.choose := legal z _ hz
      rw [eq] at hz'
      exact hz'
    exact low out cut day amount y
  obtain ⟨o,fit⟩ := (trial_iff ..).mp ok
  obtain ⟨w,h,read⟩ := extendGroup p out a b other cut day amount terms r s xs g ord stat o fit f good
  refine ⟨w,h,?_⟩
  intro y n req
  rw [read]
  exact congrArg some (matchAll y n req)

local notation "Two" => BookEffective.two (H := Lawsuits Id Party)
local notation "ProofAt" => joint_iff p out a b other cut day amount terms r s xs g

theorem pairwise (ord : b ≤ a) (stat : staticRows s) (inc : paragraph Tag.suit ∈ g) :
    Joint request ↔ Try (Inside.docket cut day xs) r g ∧
      ∀ y n z m, request y n → request z m → Joint (Two y n z m) := by
  constructor
  · intro sol
    refine ⟨((ProofAt) request ord stat inc |>.mp sol).1,?_⟩
    obtain ⟨w,h,e⟩ := sol
    intro y n z m hy hz
    refine ⟨w,h,?_⟩
    rintro u v (⟨rfl,rfl⟩|⟨rfl,rfl⟩)
    · exact e u v hy
    exact e u v hz
  rintro ⟨ok,pairs⟩
  apply ((ProofAt) request ord stat inc).mpr
  refine ⟨ok,?_,?_⟩
  · intro y n hy
    exact (((ProofAt) _ ord stat inc).mp (pairs y n y n hy hy)).2.1 y n (.inl ⟨rfl,rfl⟩)
  intro y n z m hy hz
  exact (((ProofAt) _ ord stat inc).mp (pairs y n z m hy hz)).2.2 y n z m
    (.inl ⟨rfl,rfl⟩) (.inr ⟨rfl,rfl⟩)


theorem finite (ord : b ≤ a) (stat : staticRows s) (inc : paragraph Tag.suit ∈ g)
    (qs : List (Hist × Nat)) :
    Joint (fun y n => (y,n) ∈ qs) ↔ Try (Inside.docket cut day xs) r g ∧
      BookEffective.check (qs.map fun t => ((Sig) t.1,t.2)) = true := by
  let row := fun t : Hist × Nat => ((Sig) t.1,t.2)
  have crit := (ProofAt) (fun y n => (y,n) ∈ qs) ord stat inc
  constructor
  · intro sol
    have facts := crit.mp sol
    obtain ⟨w,_,hit⟩ := sol
    refine ⟨facts.1, BookEffective.feasible _ (BookEffective.value p out a b other cut day amount terms s w) ?_⟩
    intro t ht
    obtain ⟨⟨y,n⟩,hy,rfl⟩ := List.mem_map.mp ht
    refine ⟨facts.2.1 y n hy,?_⟩
    exact congrArg (fun v : Option Nat => v.getD 0) (hit y n hy)
  rintro ⟨ok,pass⟩
  have every := (BookEffective.check_iff _).mp pass
  apply crit.mpr
  refine ⟨ok,?_,?_⟩
  · intro y n hy
    exact (every (row (y,n)) (List.mem_map_of_mem row hy)).1
  intro y n z m hy hz eq
  have a₁ := (every (row (y,n)) (List.mem_map_of_mem row hy)).2
  have a₂ := (every (row (z,m)) (List.mem_map_of_mem row hz)).2
  exact a₁.symm.trans ((congrArg (BookEffective.assign (qs.map row)) eq).trans a₂)

end Obligations.Audit.BookDiagnosis.Filing
