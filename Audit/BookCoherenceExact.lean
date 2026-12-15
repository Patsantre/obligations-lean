import Audit.BookCoherenceWhole
namespace Obligations.Audit.BookFill.Identity
open Consistency Composition Paragraphs ParagraphSources RegistryIdentity BookReadings BookChronology
open BookSuretyPayment
variable {Id Party I : Type} [DecidableEq Id] [DecidableEq Party] {r : Profile}
variable (d : Case Id Party r)
local notation "D" => rest d.terms d.rows
local notation "R" => refsAt (location d.p d.cut d.day D)
local notation "W" => whole d.p d.out d.a d.b d.other d.cut d.day d.amount D
local notation "F" => BookColumns.book R W
local notation "A" => fun xs => assess (stamp d.cut d.day xs) r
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

theorem archive_exact105 :
    BookCoherence.uniform R PlanD mark r ScopeD ↔ overlaps (docketLink d mark) L Upper := by
  refine ⟨?_,sufficient105 d mark⟩
  intro good
  obtain ⟨_,w,h⟩ := good
  let o := fun xs => atHistory R PlanD mark r ((B) xs) w
  have one (xs) : ∃ n : Nat, (L) xs ≤ n ∧ n ≤ (Upper) xs ∧
      o xs (.inl (.inl .surviving)) = some n ∧ o xs (.inr U) = some n := by
    have on := active d.p d.out d.a d.b d.other d.cut d.day d.amount d.terms d.rows
      (paragraph Tag.suit) ((B) xs)
    obtain ⟨v,e,wv,ext⟩ := h ((B) xs) rfl (paragraph Tag.suit,()) on
    change Nat at v
    have bounds := (BookChronology.range d.cut d.day d.amount (summaryOf d.out d.cut d.day xs) v).mp wv
    exact ⟨v,bounds.1,bounds.2,ext (.inl .surviving) _ rfl,e⟩
  let n := fun xs => (one xs).choose
  have hit (xs) : (L) xs ≤ n xs ∧ n xs ≤ (Upper) xs ∧
      o xs (.inl (.inl .surviving)) = some (n xs) ∧ o xs (.inr U) = some (n xs) :=
    (one xs).choose_spec
  apply (intervals_exact ..).mp
  refine ⟨n,fun xs => ⟨(hit xs).1,(hit xs).2.1⟩,?_⟩
  have eq (xs ys) (k : IdentityCompact.Column (K := BookSuretyPayment.Key ⊕ d.X) R)
      (e : label R PlanD mark r ((B) xs) k = label R PlanD mark r ((B) ys) k) :
      o xs k = o ys k :=
    @congrArg _ (IdentityCompact.Cell R F k) _ _
      (fun t : Label R PlanD T k => w ⟨k,t⟩) e
  rintro xs ys (same|same)
  · exact Option.some.inj ((hit xs).2.2.1.symm.trans
      ((eq xs ys (.inl (.inl .surviving)) same).trans (hit ys).2.2.1))
  exact Option.some.inj ((hit xs).2.2.2.symm.trans
    ((eq xs ys (.inr U) same).trans (hit ys).2.2.2))

end Obligations.Audit.BookFill.Identity
