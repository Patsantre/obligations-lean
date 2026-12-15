import Audit.BookOptionCoverDecision
import Audit.BookEffectiveIntegration
namespace Obligations.Audit.BookOptionCover
open Consistency Composition Paragraphs ParagraphFields RegistryIdentity LocalVariants BookReadings
set_option maxRecDepth 8192
set_option maxHeartbeats 2500000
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


set_option quotPrecheck false
local notation "Scope" => @BookChronology.histories Id Party cut day
local notation "Req" => Subtype (Scope) × (Paragraph × Unit)
local notation "Loc" => keyOf R P (Mark) r (Scope)
local notation "Worlds" => World R P (Option SuretyConsistency.FilingBounds)
local notation "Eligible" => variableAt R (Scope)
local notation "Wr" => BookGround.wrote R P (Mark) r (Scope)
local notation "Val" => ∀ u, (Scope) u → validAt R P u r

variable (hs : List (Lawsuits Id Party))
local notation "Js" => batch p out a b other cut day amount terms r s hs
local notation "Rep" => represented p out a b other cut day amount terms s hs
local notation "Rel" => relevant R P (Mark) r (Scope) (Js)

local notation "Quiet" => quiet p out a b other cut day amount terms s
local notation "C" => BookGround.certified R P (Mark) r (Scope)
local notation "Groups" => (batch p out a b other cut day amount terms r s [[]])
local notation "Options" => menu R P
local notation "Candidates" => fun init : Worlds => @expand _ _ (Classical.typeDecidableEq _)
  ((Options) init) (BookLocalGlobal.selectLocal R P init) (Js)


local notation "Single" => fun z => z = B₀
local notation "Short" => fun init : Worlds => @expand _ _ (Classical.typeDecidableEq _)
  ((Options) init) (BookLocalGlobal.selectLocal R P init) (Groups)

local notation "Rows" => sheets105 p out a b other cut day amount terms r s
def start (o : Full V) : Worlds :=
  fun k => IdentityCompact.combine R F o (fun _ => none) k.1

local notation "Start" => start p out a b other cut day amount terms s
local notation "Read" => BookCoupled.read p out a b other cut day amount terms r s
local notation "OK" => fun w => ∀ u, (Scope) u → ∀ i, answers R P (Mark) r u i w

theorem ready105 (ord : b ≤ a) (fixed : staticRows s) (v : validAt R P B₀ r) :
    Val := by
  have old := (ready_iff p out a b other cut day amount terms [] r s).mp
    ((valid_whole _ _ _ _ _ _ _ _ _ _ _ ord).mp v)
  intro u hu
  rw [show u = (At) u.history from hu]
  apply (valid_whole _ _ _ _ _ _ _ _ _ _ _ ord).mpr
  apply (ready_iff p out a b other cut day amount terms u.history r s).mpr
  intro j m root
  have readyAt := old j m root
  unfold ready BookFill.input at readyAt ⊢
  rw [(fixed j m).1 u.history []]
  exact readyAt

theorem intake105 (ord : b ≤ a) (fixed : staticRows s) (o : Full V)
    (eqV : BookBasis.Equality V) (ks : List (Keys))
    (enough : ∀ w ∈ (Short) ((Start) o), BookBasis.detects ((Rows) w) ks) :
    C ↔ validAt R P B₀ r ∧ @test _ _ eqV.test ks (((Short) ((Start) o)).map (Rows)) = true := by
  have iff (v : validAt R P B₀ r) := decide105 p out a b other cut day amount terms r s
    ((Start) o) (ready105 p out a b other cut day amount terms r s ord fixed v) fixed eqV ks enough
  exact ⟨fun h => ⟨h.2.2.1 B₀ rfl,(iff (h.2.2.1 B₀ rfl)).mp h⟩,fun h => (iff h.1).mpr h.2⟩

theorem requested105 (ord : b ≤ a) (fixed : staticRows s) (qs : List (Hist × Nat)) :
    ((Val) ∧ ∃ w : Worlds, (OK) w ∧
      ∀ t ∈ qs, (Read) w t.1 (.inl .surviving) = some t.2) ↔
    C ∧ BookEffective.check (qs.map fun t => ((Sig) t.1,t.2)) = true := by
  have cert := BookGround.exact R P (Mark) r (Scope) ⟨B₀,rfl⟩
    (active105 p out a b other cut day amount terms s)
  have split := BookEffective.amounts105 p out a b other cut day amount terms r s ord fixed qs
  constructor
  · intro h
    have passed := (split.mp h).2.2
    obtain ⟨v,w,g,_⟩ := h
    exact ⟨cert.mpr ⟨v,w,g⟩,passed⟩
  rintro ⟨c,ok⟩
  obtain ⟨v,w,g⟩ := cert.mp c
  exact split.mpr ⟨v B₀ rfl,⟨w,g B₀ rfl⟩,ok⟩

theorem review105 (ord : b ≤ a) (fixed : staticRows s) (qs : List (Hist × Nat))
    (o : Full V) (eqV : BookBasis.Equality V) (ks : List (Keys))
    (enough : ∀ w ∈ (Short) ((Start) o), BookBasis.detects ((Rows) w) ks) :
    ((Val) ∧ ∃ w : Worlds, (OK) w ∧
      ∀ t ∈ qs, (Read) w t.1 (.inl .surviving) = some t.2) ↔
    validAt R P B₀ r ∧ (@test _ _ eqV.test ks (((Short) ((Start) o)).map (Rows)) &&
      BookEffective.check (qs.map fun t => ((Sig) t.1,t.2))) = true := by
  have h := requested105 p out a b other cut day amount terms r s ord fixed qs
  have g := intake105 p out a b other cut day amount terms r s ord fixed o eqV ks enough
  rw [h,g,Bool.and_eq_true,and_assoc]

end Obligations.Audit.BookOptionCover
