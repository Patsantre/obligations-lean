import Audit.BookForestDepth
namespace Obligations.Audit.BookForest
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
local notation "D" => BookFill.rest terms s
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


local notation "Cells" => BookCoherence.Key R P (Option SuretyConsistency.FilingBounds)
local notation "Contents" => fun k : Cells => IdentityCompact.Cell R F k.1
local notation "Bags" => fun (i : Paragraph) (q : Req) => q.2.1 = i
local notation "Allowed" => fun i w => ∀ q : Req, (Bags) i q → answers R P (Mark) r q.1.val q.2 w
local notation "C" => BookGround.certified R P (Mark) r (Scope)

theorem archive105 (v : Val) (base : Worlds) (f : Forest Paragraph)
    (uses : Paragraph → (Cells) → Prop)
    (inc : includes R P (Mark) r (Scope) (Bags) uses)
    (paths : connected f uses) (bound : ∀ i, f.level i ≤ 104) :
    C ↔ roots (V := Contents) f (Allowed) uses 104 :=
  bounded R P (Mark) r (Scope) f (Bags) uses ⟨B₀,rfl⟩
    (BookOptionCover.active105 p out a b other cut day amount terms s) v base
    (fun q => ⟨q.2.1,rfl⟩) inc paths 104 bound

theorem journals105 (v : Val) (base : Worlds) (f : Forest (Req))
    (paths : connected f (touches R P (Mark) r (Scope))) :
    C ↔ ∀ n, roots (V := Contents) f
      (fun i w => ∀ q : Req, q = i → answers R P (Mark) r q.1.val q.2 w)
      (touches R P (Mark) r (Scope)) n :=
  unbounded R P (Mark) r (Scope) f (fun i q => q = i) _ ⟨B₀,rfl⟩
    (BookOptionCover.active105 p out a b other cut day amount terms s) v base
    (fun q => ⟨q,rfl⟩) (allKeys R P (Mark) r (Scope)) paths

end Obligations.Audit.BookForest
