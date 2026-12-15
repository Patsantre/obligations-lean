import Audit.BookClaimPolicyModel
namespace Obligations.Audit.BookClaimPolicyCompletion

open BookClaimSetoff (Timing basisDay)
open BookClaimSetoffCase (data link u balances)
open BookClaimMixedTests (r)
open BookClaimRationalOrder (Trial)
open BookClaimCessionTests (buyer)
open BookOverdue (day)
open BookPointLinks (Receipt)
open BookClaimOpening (Key source)
open AssignedSetoff (Reading)
set_option maxRecDepth 8192
set_option maxHeartbeats 8000000

open BookClaimBookCheck
variable (k z : Nat) (s : Timing) (law pact : Option Bool) (a : Reading)
def answer (k : Nat) (early : Bool) (law pact : Option Bool) : Option (Nat × Bool) :=
  if early || law == some true || pact == some true then some (0,true)
  else if law.isNone || pact.isNone then none else some (k,true)

theorem formula (pos : 0 < k) (le : z ≤ 29*k) :
    readBack k z s law pact a =
      answer k (decide (a = .sarbash2016 ∨ a = .inclusive322 ∧ s = .maturity)) law pact := by
  rw [BookClaimPolicyTests.agree k z s law pact pos le a,
    BookClaimSetoff.verify,BookClaimSetoff.decision]
  simp [answer,or_assoc]
  split <;> simp_all
  cases law <;> cases pact <;> simp

def resolves (o : Option Bool) (b : Bool) := o = none ∨ o = some b

theorem table (early : Bool) (pos : 0 < k) (n : Nat) :
    answer k early law pact = some (n,true) ↔
    ∀ x y : Bool, resolves law x → resolves pact y →
      answer k early (some x) (some y) = some (n,true) := by
  have both : ∀ p : Bool → Prop, (∀ b, p b) ↔ p false ∧ p true := by
    intro p
    exact ⟨fun h => ⟨h false,h true⟩,fun h b => by cases b; exact h.1; exact h.2⟩
  cases early <;> rcases law with (_|(_|_)) <;> rcases pact with (_|(_|_)) <;>
    simp [answer,resolves,both] <;> omega

theorem unanimous (pos : 0 < k) (le : z ≤ 29*k) (n : Nat) :
    readBack k z s law pact a = some (n,true) ↔
    ∀ x y : Bool, resolves law x → resolves pact y →
      readBack k z s (some x) (some y) a = some (n,true) := by
  simp only [formula k z s _ _ a pos le]
  exact table k law pact _ pos n

end Obligations.Audit.BookClaimPolicyCompletion
