import Audit.BookIntakePairs
namespace Obligations.Audit.BookFill.Intake
open Consistency Composition Paragraphs ParagraphSources RegistryIdentity BookReadings BookChronology
open BookSuretyPayment
open Surety (Moment ConsecutivePayments PostedPayments)
variable {Id Party : Type} [DecidableEq Id] [DecidableEq Party]


open Versions
variable {Bank I : Type} [DecidableEq Bank] (zs : I → Packet Party Bank)
  (held : I → Bool) (r : Profile)

def checkTwo (i j : I) :=
  checkReading (zs ∘ Catalog.couple i j) (held ∘ Catalog.couple i j) [false,true] r

theorem pair_required (ok : complete zs held r) (i j : I) :
    checkTwo zs held r i j = true :=
  required_check _ _ _ _ (by intro k; cases k <;> simp) ((pairs zs held r).mp ok i j)

theorem all_cases (counter : ∀ i, TillLink (zs i).till (zs i).q) :
    complete zs held r ↔ ∀ i j, checkTwo zs held r i j = true := by
  refine ⟨pair_required zs held r,?_⟩
  intro h
  apply (pairs zs held r).mpr
  intro i j
  exact (checkReading_exact _ _ [false,true] r (by intro k; cases k <;> simp)
    (fun k => counter (Catalog.couple i j k))).mp (h i j)

theorem small_failure (counter : ∀ i, TillLink (zs i).till (zs i).q) :
    ¬complete zs held r ↔ ∃ i j, checkTwo zs held r i j = false := by
  rw [all_cases zs held r counter]
  constructor
  · intro no
    apply Classical.byContradiction
    intro impossible
    apply no
    intro i j
    cases h : checkTwo zs held r i j with
    | true => rfl
    | false => exact (impossible ⟨i,j,h⟩).elim
  rintro ⟨i,j,failed⟩ all
  exact Bool.noConfusion (failed.symm.trans (all i j))

theorem sarbash_all (counter : ∀ i, TillLink (zs i).till (zs i).q) :
    complete zs held sarbash ↔ ∀ i j, checkTwo zs held sarbash i j = true :=
  all_cases zs held sarbash counter

end Obligations.Audit.BookFill.Intake
