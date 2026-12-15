import Audit.BookFillFinalLaw
namespace Obligations.Audit.BookFill
open Consistency Composition Paragraphs ParagraphSources RegistryIdentity BookReadings
open Surety (Moment)
open BookExit hiding t
variable {P : Type} [DecidableEq P]
local instance : DecidableEq Chapter := by
  intro a b; cases a <;> cases b <;> first | exact isTrue rfl | exact isFalse (by intro h; cases h)

local instance : DecidableEq Paragraph := by
  rintro ⟨c,i⟩ ⟨d,j⟩
  by_cases same : c = d
  · subst d
    by_cases num : i = j
    · subst j; exact isTrue rfl
    exact isFalse (by intro eq; cases eq; exact num rfl)
  exact isFalse (by intro eq; cases eq; exact same rfl)


set_option maxHeartbeats 4000000
set_option maxRecDepth 8192

private def aliases : List Paragraph :=
  [⟨.notion,2⟩,
   ⟨.performance,4⟩,
   ⟨.performance,13⟩,
   ⟨.performance,15⟩,
   ⟨.performance,16⟩,
   ⟨.performance,19⟩,
   ⟨.performance,20⟩,
   ⟨.security,2⟩,
   ⟨.security,3⟩,
   ⟨.security,6⟩,
   ⟨.security,7⟩,
   ⟨.security,8⟩,
   ⟨.security,13⟩,
   ⟨.security,18⟩,
   ⟨.security,25⟩,
   ⟨.security,27⟩,
   ⟨.succession,1⟩,
   ⟨.succession,2⟩,
   ⟨.liability,11⟩,
   ⟨.liability,14⟩,
   ⟨.termination,2⟩,
   ⟨.termination,10⟩,
   ⟨.termination,12⟩]

private theorem alias_mem (n : Paragraph) (h : n ∉ roots) : n ∈ aliases := by
  have check : ParagraphReview.paragraphs.all (fun j => decide (leader j = j) || decide (j ∈ aliases)) = true := rfl
  have k := List.all_eq_true.mp check n (ParagraphReview.covers _)
  simp only [Bool.or_eq_true,decide_eq_true_eq] at k
  rcases k with eq|hit
  · exact False.elim (h (eq ▸ leader_root n))
  exact hit

def HasFacts (j : Paragraph) := ∃ args, Nonempty (instanceAt j args).History

private theorem fromItem {Y : Type} {W : Y → Type} {j : Paragraph} (a : Item String String W j) :
    HasFacts j := ⟨a.src.args,⟨a.src.facts []⟩⟩

private theorem fromBlock {K : Type} [DecidableEq K] (b : Block K) (s : b.Source) (i : K) :
    HasFacts (b.root i) := ⟨b.args i,⟨s.facts i⟩⟩

namespace ChargeTests
open Surety BookReadings BookSanctionTests BookChronology PerformanceActors Consistency
open BookPaymentLiabilityTests (c)
open BookCashBankTests (L over snd2 award2 rates check2)
local notation "Q" => ctx policy
local notation "G" => securityBlock String
local notation "PA" => snd2.suspension.get (by rfl)
set_option maxRecDepth 8192
set_option maxHeartbeats 3500000


local notation "U0" => (fun _ : Unit => Unit)
theorem alias_facts (f : Finale P) (n : Paragraph) (h : n ∉ roots) : HasFacts n := by
  have list := alias_mem n h
  simp only [aliases,List.mem_cons,List.not_mem_nil,or_false] at list
  rcases list with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · exact fromBlock (groupBlock groupCase) (groupSource groupCase) .personal
  · have sample := fromItem (refusal limited 1500 c U0)
    exact sample
  · exact fromBlock (tillBlock counter) (tillSource counter) .fee
  · exact fromBlock (workBlock String) (workSource repair) .choice
  · exact fromBlock (workBlock String) (workSource repair) .substitute
  · exact fromBlock (groupBlock groupCase) (groupSource groupCase) .joint
  · exact fromBlock (groupBlock groupCase) (groupSource groupCase) .joint
  · have sample := fromItem (tariffItem limited Q U0)
    exact sample
  · have sample := fromItem (tariffItem limited Q U0)
    exact sample
  · have sample := fromItem (bondItem limited ordinary U0)
    exact sample
  · have sample := fromItem (bondItem limited ordinary U0)
    exact sample
  · have sample := fromItem (bondItem limited ordinary U0)
    exact sample
  · exact fromBlock (guarantee String) (guaranteeSource (L over) "кандидат" snd2.review PA) .call
  · exact fromBlock (guarantee String) (guaranteeSource (L over) "кандидат" snd2.review PA) .packet
  · exact fromBlock (priceBlock String) (priceSource invoice true 50) .earnest
  · exact fromBlock (priceBlock String) (priceSource invoice true 50) .fund
  · have sample := fromItem (resaleItem limited splitSale provedIV U0)
    exact sample
  · have sample := fromItem (resaleItem limited splitSale provedIV U0)
    exact sample
  · have sample := fromItem (actorItem Q staff U0)
    exact sample
  · exact fromBlock (workBlock String) (workSource repair) .delay
  · exact ⟨finalArgs P .accord,⟨finalFacts f .accord⟩⟩
  · exact fromBlock (workBlock String) (workSource repair) .route
  · exact ⟨finalArgs P .endings,⟨finalFacts f .endings⟩⟩
end ChargeTests
end Obligations.Audit.BookFill
