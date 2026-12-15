import Audit.BookRepairTransport
import Audit.BookFillFinalClose
namespace Obligations.Audit.BookRepairDefault
open BookFill Consistency Composition Paragraphs ParagraphSources RegistryIdentity BookReadings BookChronology BookSuretyPayment
set_option maxRecDepth 8192
set_option maxHeartbeats 2500000
variable {P : Type} [DecidableEq P]
variable (f : Finale P) (t : BookReadings.Terms) (r : Profile)
variable {K : Type} [DecidableEq K] (grp : Block K)
local notation "W" => grp.fields String P (FinalValue f)
variable (files : Lawsuits String P) (last : LastGroup grp)

theorem finalStable (x y : Full W) (same : ∀ i, x (finalColumn i) = y (finalColumn i))
    (hx : allFit t files r (closeRows f grp last) x) :
    allFit t files r (closeRows f grp last) y := by
  intro j need root
  have a := hx j need root
  obtain ⟨i,rfl⟩ := last.covers j need root
  unfold closeRows at a ⊢
  rw [inserted finalRoot _ _ final_distinct] at a ⊢
  obtain ⟨v,hv,ex⟩ := a
  refine ⟨v,hv,?_⟩
  change ParagraphFields.extendsReport y (finalLine f grp i v)
  change ParagraphFields.extendsReport x (finalLine f grp i v) at ex
  rintro (j | (_ | (l | (_ | (_ | (_ | (_ | (a | (c | (b | (k | z))))))))))) w e
  all_goals try contradiction
  exact (same z).symm.trans (ex (finalColumn z) w e)

variable {second : BookDeposit.Ledger String} (w : GroupFile second)
variable (prior : (pluralBlock w).Source) (e : ExchangeCase w)
variable {Bank : Type} [DecidableEq Bank] (till : Till String Bank)

def source (job : WorkCase String) :=
  combineSource (exchangeBundle w) (tillBlock till) (tillApart w till)
    (combineSource (workBundle w) (exchangeBlock String) (exchangeApart w)
      (combineSource (pluralBlock w) (workBlock String) (workApart w) prior
        (workSource job)) (exchangeSource e)) (tillSource till)

open BookFill.ChargeTests
theorem throughTill : transfer t r (tillBundle w till)
    (source w prior e till repair) (source w prior e till hypotheticalRepair)
    (onLeft (onLeft (onRight changed))) := by
  exact extendLeft t r _ _ _ _ _ (tillSource till) (tillApart w till)
    (extendLeft t r _ _ _ _ _ (exchangeSource e) (exchangeApart w)
      (extendRight t r _ _ _ _ _ prior (workApart w) (repairTransfer t r)))

end Obligations.Audit.BookRepairDefault
