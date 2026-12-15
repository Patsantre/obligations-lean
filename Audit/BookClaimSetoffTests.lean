import Audit.BookClaimSetoffJoint
namespace Obligations.Audit.BookClaimSetoffTests
open BookClaimRationalOrder BookClaimSetoff BookClaimSetoffJoint
open BookClaimSetoffCase (link data)
open BookClaimRationalJoint (answer)
open BookOverdue (day)
open AssignedSetoff (Reading)
set_option maxRecDepth 8192
set_option maxHeartbeats 6000000

def reached (s : Timing) (r : Reading) :=
  ∃ t : Trial data, ∃ q u, outcome s (some false) (some false) r t q u true

theorem profiles :
    (∀ s, ¬ reached s .sarbash2016) ∧ reached .basis .inclusive322 ∧
    ¬ reached .maturity .inclusive322 ∧ (∀ s, reached s .plenum54) := by
  simp [reached,canClose,enabled,banned,unresolved]

theorem identical (s : Timing) (law pact : Option Bool) :
    data.n.delivery = .received (day 12) ∧
    posted s law pact .sarbash2016 =
    BookStrict.amount (BookStrict.strict (BookClaimSetoff.data s law pact) (some (day 12))) := by
  exact ⟨rfl,congrArg BookStrict.amount (BookSetoffNotice.journal _ _)⟩

theorem witness105 :
    (¬ answer link true ∧ answer link false) ∧
    (∀ s, ¬ reached s .sarbash2016) ∧ reached .basis .inclusive322 ∧
    ¬ reached .maturity .inclusive322 ∧ (∀ s, reached s .plenum54) ∧
    (∀ s law pact, data.n.delivery = .received (day 12) ∧
      posted s law pact .sarbash2016 =
        BookStrict.amount (BookStrict.strict (BookClaimSetoff.data s law pact) (some (day 12)))) ∧
    (∀ s law pact r, (¬ ∃ t : Trial data, ∃ q u x, outcome s law pact r t q u x) ↔
      ¬ banned s law pact r ∧ unresolved law pact) :=
  ⟨BookClaimSetoffCase.before,profiles.1,profiles.2.1,profiles.2.2.1,profiles.2.2.2,identical,gap⟩

end Obligations.Audit.BookClaimSetoffTests
