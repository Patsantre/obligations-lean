import Audit.BookGroundPreserve
import Audit.BookCoherenceExact
namespace Obligations.Audit.BookGround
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
local notation "Doc" => docket d.out d.cut d.day d.amount


set_option maxRecDepth 8192
local notation "Sol" => fits R PlanD mark r ScopeD
local notation "Idx" => Lawsuits Id Party
local notation "K" => Sum.inl (β := d.X) BookSuretyPayment.Key.surviving
local notation "Link" => docketLink d mark
def selection (n : Idx → Nat) :=
  (∀ xs, (L) xs ≤ n xs ∧ n xs ≤ (Upper) xs) ∧ ∀ xs ys, Link xs ys → n xs = n ys

def printed (n : Idx → Nat) :=
  ∃ w, Sol w ∧ ∀ xs : Idx, publish R PlanD mark r ScopeD w K (mark ((B) xs) K) = some (some (n xs))

theorem print (n : Idx → Nat) (h : selection d mark n) : printed d mark n := by
  obtain ⟨bounds,keep⟩ := h
  obtain ⟨o,base,moves⟩ := shared_sheet d.p d.out d.a d.b d.other d.cut d.day d.amount
    d.terms r d.rows d.ord d.fixed d.good
  have agree : agrees R PlanD mark r ScopeD (archiveSheet d n o base) := by
    rintro b hb c hc (k|s) e
    · have eq : mark b = mark ((B) b.history) := congrArg mark hb
      have eq' : mark c = mark ((B) c.history) := congrArg mark hc
      have hit : mark ((B) b.history) k = mark ((B) c.history) k :=
        (congrFun eq k).symm.trans (Eq.trans e (congrFun eq' k))
      cases k with
      | inr => rfl
      | inl k =>
        cases k <;> first | rfl | exact congrArg some (keep _ _ (.inl hit))
    by_cases suit : U = s
    · subst s
      have same : (Doc) b.history = (Doc) c.history := e
      have amount := keep b.history c.history (.inr same)
      change archived d n o base b.history U = archived d n o base c.history U
      simp only [archived,dif_pos rfl,dif_pos trivial,amount]
    change archived d n o base b.history s = archived d n o base c.history s
    simp only [archived,dif_neg suit]
  obtain ⟨w,ok,eq⟩ := preserve R PlanD mark r ScopeD o d.good.1
    (archiveSheet d n o base) (archive_fit d n o base (fun xs => moves xs _ (bounds xs))) agree
  refine ⟨w,ok,?_⟩
  intro xs
  have on := BookFill.active d.p d.out d.a d.b d.other d.cut d.day d.amount d.terms d.rows
    (paragraph Tag.suit) ((B) xs)
  obtain ⟨v,e,_,ext⟩ := ok ((B) xs) rfl (paragraph Tag.suit,()) on
  change Nat at v
  have hit : w ⟨.inl K,mark ((B) xs) K⟩ = some v := ext K _ rfl
  have right : w ⟨.inl K,mark ((B) xs) K⟩ = some (n xs) := eq ((B) xs) rfl K
  rw [← Option.some.inj (hit.symm.trans right)]
  exact (publish_exact _ _ _ _ _ _ ok _ _ _).mpr ⟨(B) xs,rfl,rfl,(paragraph Tag.suit,()),on,v,e,rfl⟩
end Obligations.Audit.BookGround
