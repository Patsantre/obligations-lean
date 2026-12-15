import Audit.BookSiteMoves
import Audit.BookEarlyTests
namespace Obligations.Audit.BookSite
open Consistency Composition

open PlaceOfPerformance
variable {P A L : Type}

open TimingOfSale EarlyPerformanceConsistency
variable [DecidableEq L] (p : L) (ms : List (Move L)) (a : Assessment History Unit)
  (atSite : L)

def attempt : Tender L := ⟨a.history.offered,atSite,a.history.accepted⟩

def assess :=
  let t := attempt a atSite
  t.assess (location p t.day ms) a.history.period a.history.policy

/-- Вывод именно об отказе из-за досрочности. Другая причина
отказа требует самостоятельной проверки. -/
def reviewAt : Option Bool :=
  if (assess p ms a atSite).2 then some (review a.history) else none

theorem scope (o : Outcome) (w : Witness early a o) :
    (assess p ms a atSite).1 = o.timing ∧
    (reviewAt p ms a atSite = some o.reviewRefusal ↔
      atSite = location p a.history.offered ms) ∧
    (reviewAt p ms a atSite = some true ↔
      atSite = location p a.history.offered ms ∧ early.gap a .breachOfGoodFaith) := by
  rw [BookEarly.forced a o w]
  by_cases e : atSite = location p a.history.offered ms <;>
    simp [assess,Tender.assess,attempt,reviewAt,e,BookEarly.answer,early]

theorem old_address (m : Move L) (effective : m.change.effectiveDay ≤ a.history.offered) :
    reviewAt m.old [m] a m.old = none := by
  simp [reviewAt,assess,Tender.assess,attempt,single,Change.placeOn,effective,Ne.symm m.change.different]

theorem change_matters (q : L) (xs : List (Move L)) :
    (∀ site, assess p ms a site = assess q xs a site) ↔
      location p a.history.offered ms = location q a.history.offered xs := by
  constructor
  · intro h
    simpa [assess,Tender.assess,attempt] using h (location p a.history.offered ms)
  intro h site
  simp [assess,Tender.assess,attempt,h]

end Obligations.Audit.BookSite
