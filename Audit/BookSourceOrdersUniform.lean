import Audit.BookSourceOrdersOptions
import Audit.BookDiagnosisRequests
namespace Obligations.Audit.BookSourceOrders
open BookDiagnosis BookDiagnosis.Filing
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
local notation "P" => BookColumns.plan R W
local notation "Mark" => BookBasis.docketMark (X := X) out cut day amount
local notation "Scope" => @BookChronology.histories Id Party cut day
local notation "Hist" => Lawsuits Id Party
local notation "Read" => BookCoupled.read p out a b other cut day amount terms r s
local notation "Worlds" => World R P (Option FilingBounds)
local notation "Try" => trial R P (Mark) Scope
set_option maxHeartbeats 3000000
set_option maxRecDepth 8192
variable (xs ys : Lawsuits Id Party) (g : Group)


def required (ask : Hist → Question → Prop) (y : Hist) (n : Nat) :=
  ∃ q, ask y q ∧ n ∈ demands q

def completeData (ask : Hist → Question → Prop) :=
  ∀ y q, ask y q → coveredAll q = true

def uniform (ask : Hist → Question → Prop) :=
  ∃ w : Worlds, (∀ q : Subtype Scope × (Paragraph × Unit), q.2.1 ∈ g →
      condition R P (Mark) Scope r q w) ∧
    ∀ y q, ask y q → ∀ f, BookPriority.completes q.data f →
      ∃ n, (Read) w y (.inl .surviving) = some n ∧
        Witness ProperPerformanceConsistency.performance
          (hearing q (BookPriority.search f (BookPriority.route q.origin)) n) .proper

variable (ask : Lawsuits Id Party → Question → Prop)
local notation "Uniform" => uniform p out a b other cut day amount terms r s
local notation "AllRows" => ParagraphReview.paragraphs

theorem common : Uniform g ask ↔ completeData ask ∧
    Filing.joint p out a b other cut day amount terms r s g (required ask) := by
  constructor
  · rintro ⟨w,ok,v⟩
    have hits (y : Hist) (q : Question) (h : ask y q) :=
      (confirmation q ((Read) w y (.inl .surviving))).mp ((determination ..).mpr (v y q h))
    refine ⟨fun y q h => (hits y q h).1,w,ok,?_⟩
    rintro y n ⟨q,h,m⟩
    exact (hits y q h).2 n m
  rintro ⟨cov,w,ok,v⟩
  refine ⟨w,ok,fun y q h => ?_⟩
  exact (determination ..).mp ((confirmation ..).mpr
    ⟨cov y q h,fun n m => v y n ⟨q,h,m⟩⟩)

def inRange (ask : Hist → Question → Prop) :=
  ∀ y n, required ask y n → lo amount (summaryOf out cut day y) ≤ n ∧
    n ≤ hi amount (summaryOf out cut day y)

theorem group (ord : b ≤ a) (stat : staticRows s) (inc : paragraph Tag.suit ∈ g) :
    Uniform g ask ↔ completeData ask ∧ Try (Inside.docket cut day xs) r g ∧
      inRange out cut day amount ask ∧ Filing.agrees out cut day amount (required ask) := by
  rw [common,Filing.joint_iff p out a b other cut day amount terms r s xs g _ ord stat inc]
  rfl

theorem uniform105 (ord : b ≤ a) (stat : staticRows s) :
    Uniform AllRows ask ↔ completeData ask ∧ BookGround.certified R P (Mark) r Scope ∧
      inRange out cut day amount ask ∧ Filing.agrees out cut day amount (required ask) := by
  rw [group p out a b other cut day amount terms r s [] _ _ ord stat (ParagraphReview.covers _),
    Filing.certificate105 p out a b other cut day amount terms r s [] ord stat]

def entries (ls : List (Hist × Question)) := ls.bind fun u =>
  (demands u.2).map fun n => (u.1,n)

theorem member (ls : List (Hist × Question)) (y : Hist) (n : Nat) :
    (y,n) ∈ entries ls ↔ required (fun z q => (z,q) ∈ ls) y n := by
  rw [entries,bindMem]
  constructor
  · rintro ⟨⟨z,q⟩,m,h⟩
    obtain ⟨v,a,e⟩ := List.mem_map.mp h
    cases e
    exact ⟨q,m,a⟩
  rintro ⟨q,h,m⟩
  exact ⟨(y,q),h,List.mem_map.mpr ⟨n,m,rfl⟩⟩

theorem finiteOrders (ls : List (Hist × Question)) :
    Uniform g (fun y q => (y,q) ∈ ls) ↔
      ls.all (fun u => coveredAll u.2) = true ∧
      Filing.joint p out a b other cut day amount terms r s g (fun y n => (y,n) ∈ entries ls) := by
  have e : (fun y n => (y,n) ∈ entries ls) = required (fun z q => (z,q) ∈ ls) :=
    funext fun y => funext fun n => propext (member ls y n)
  rw [common,e,List.all_eq_true]
  exact and_congr_left fun _ => ⟨fun h u => h u.1 u.2,fun h y q => h (y,q)⟩

end Obligations.Audit.BookSourceOrders
