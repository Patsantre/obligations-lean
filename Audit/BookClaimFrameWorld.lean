import Audit.BookClaimFrameRows
namespace Obligations.Audit.BookClaimFrameWorld
open BookFill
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
open BookEffective (patch extend read_patch other_patch suit_patch baseCommon)
local notation "Here" => fun w xs => ∀ i, answers R P (Mark) r ((At) xs) i w
local notation "One" => fun w xs j => ∃ x, (Sheet) w xs (.inr j) = some x ∧
  Witness (localAt R F j).model ((Inputs) j xs) x ∧
  extendsReport ((Read) w xs) (((W).source j).report x)


open BookInside

variable (o : Full V) (c : Picks s) (f : FilingBounds → Nat) (test : Full V → Prop)

theorem origin (ord : b ≤ a)
    (old : certified p out a b other cut day amount terms r s o c f test) :
    ∃ k, allFit terms [] r s (setSurviving o k) ∧
      BookSuretyPayment.read (setSurviving o k) = record p a b other k := by
  obtain ⟨_,w,h,t⟩ := old
  have real := baseCommon p out a b other cut day amount terms r s w (h _ rfl)
  have acc := (BookColumns.joint R W ((At) []) r _).mp real
  obtain ⟨core,_⟩ := (whole_exact p out a b other cut day amount D [] r _).mp acc
  obtain ⟨_,n,_,eq⟩ := (exact_result _ _ _ _ _ _ _ _ _ _ ord _).mp core
  have fit := BookAuthorArchive.fromWorld p out a b other cut day amount terms r s w h []
  rw [(t []).2.1] at fit eq
  refine ⟨_,fit,?_⟩
  funext i
  cases i <;> first | rfl | exact congrFun eq _

theorem setup (k : Nat) (h : allFit terms [] r s (setSurviving o k))
    (eq : BookSuretyPayment.read (setSurviving o k) = record p a b other k) :
    ∃ choices, base p a b other terms r s (setSurviving o k) choices := by
  exact ⟨fun q hq root => (h q hq root).choose,
    fun q hq root => (h q hq root).choose_spec,k,eq⟩

theorem replaceBase (ord : b ≤ a) (fixed : staticRows s)
    (total : BookAfterCut.total f) (proof : ∀ xs z, allFit terms xs r s z → test z)
    (init : base p a b other terms r s o c)
    (existing : ∃ x choices, certified p out a b other cut day amount terms r s x choices f test) :
    certified p out a b other cut day amount terms r s o c f test := by
  obtain ⟨_,_,valid,w,h,_⟩ := existing
  have last := (chooseBase p out a b other cut day amount terms r s ord w (h _ rfl)).1
  apply strengthen _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ proof
  apply synchronize _ _ _ _ _ _ _ _ _ _ _ _ _ ord last fixed init valid
  intro xs
  let d := (docket out cut day amount xs).history
  apply total d
  exact ((BookChronology.range cut day amount _ _).mp
    (endpoints cut day amount _ (summary_ok out cut day xs).2).1).2

theorem normalize (k : Nat) (n : Nat) :
    setSurviving (setSurviving o k) n = setSurviving o n := by
  funext j
  rcases j with (_|_|_|_|_|_)|_ <;> rfl

theorem values (h : certified p out a b other cut day amount terms r s o c f test)
    (xs : Hist) : test (setSurviving o (f ((Sig) xs))) := by
  obtain ⟨_,w,_,t⟩ := h
  rw [←(t xs).2.1]
  exact (t xs).1

theorem forgetSeed (k : Nat)
    (h : certified p out a b other cut day amount terms r s (setSurviving o k) c f test) :
    certified p out a b other cut day amount terms r s o c f test := by
  obtain ⟨valid,w,ok,t⟩ := h
  refine ⟨valid,w,ok,?_⟩
  intro xs
  obtain ⟨a1,a2,a3⟩ := t xs
  exact ⟨a1,a2.trans (normalize ..),a3⟩

end Obligations.Audit.BookClaimFrameWorld
