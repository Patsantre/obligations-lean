import Audit.BookDiagnosisMove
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
set_option maxHeartbeats 3000000
set_option maxRecDepth 8192
variable (xs ys : Lawsuits Id Party) (g : Group)

theorem sample (ord : b ≤ a) (stat : staticRows s) :
    Try (Inside.docket cut day xs) r g ↔ Sol g := by
  constructor
  · intro ok
    obtain ⟨o,fit⟩ := (trial_iff ..).mp ok
    obtain ⟨w,all,_⟩ := extendGroup p out a b other cut day amount terms r s xs g ord stat o fit _
      (low out cut day amount)
    exact ⟨w,all⟩
  exact fun h => (compact ..).mp h _

theorem faithful105 (ord : b ≤ a) (stat : staticRows s) :
    faithful R P (Mark) Scope (Inside.docket cut day xs) :=
  fun profile group => sample p out a b other cut day amount terms profile s xs group ord stat

theorem certificate105 (ord : b ≤ a) (stat : staticRows s) :
    Try (Inside.docket cut day xs) r ParagraphReview.paragraphs ↔
      BookGround.certified R P (Mark) r Scope :=
  (sample p out a b other cut day amount terms r s xs _ ord stat).trans
    (BookDiagnosis.all105 R P (Mark) Scope r ⟨(At) xs,rfl⟩)

def realizes (n : Nat) :=
  ∃ w : Worlds, (∀ q : Subtype Scope × (Paragraph × Unit), q.2.1 ∈ g →
      condition R P (Mark) Scope r q w) ∧
      (Read) w ys (.inl .surviving) = some n

def choose (n : Nat) (d : FilingBounds) :=
  max (min d.collectible d.lower) (min n (min d.collectible (d.upper + d.concurrent)))

theorem clipped (n : Nat) : within out cut day amount (choose n) := by
  intro zs
  change _ ≤ max (lo amount (summaryOf out cut day zs)) (min n (hi amount (summaryOf out cut day zs))) ∧
    max (lo amount (summaryOf out cut day zs)) (min n (hi amount (summaryOf out cut day zs))) ≤ _
  have le : lo amount (summaryOf out cut day zs) ≤ hi amount (summaryOf out cut day zs) :=
    (low out cut day amount zs).2
  omega

theorem exactRange (ord : b ≤ a) (stat : staticRows s) (inc : paragraph Tag.suit ∈ g)
    (n : Nat) :
    realizes p out a b other cut day amount terms r s ys g n ↔
      Try (Inside.docket cut day xs) r g ∧ lo amount (summaryOf out cut day ys) ≤ n ∧
      n ≤ hi amount (summaryOf out cut day ys) := by
  constructor
  · rintro ⟨w,h,e⟩
    refine ⟨(compact ..).mp ⟨w,h⟩ _,?_⟩
    have ok := h (⟨(At) ys,rfl⟩,(paragraph Tag.suit,())) inc
    obtain ⟨v,_,legal,hit⟩ := ok.2.2 ok.1
    change Nat at v
    have eq : (Read) w ys (.inl .surviving) = some v := hit (.inl .surviving) _ rfl
    have same : n = v := Option.some.inj (e.symm.trans eq)
    subst n
    exact (BookChronology.range ..).mp legal
  · rintro ⟨ok,l,u⟩
    obtain ⟨o,fit⟩ := (trial_iff ..).mp ok
    obtain ⟨w,h,read⟩ := extendGroup p out a b other cut day amount terms r s xs g ord stat o fit _
      (clipped out cut day amount n)
    refine ⟨w,h,?_⟩
    rw [read]
    change some (max (lo amount (summaryOf out cut day ys)) (min n (hi amount (summaryOf out cut day ys)))) = some n
    rw [Nat.min_eq_left u,Nat.max_eq_right l]

end Obligations.Audit.BookDiagnosis.Filing
