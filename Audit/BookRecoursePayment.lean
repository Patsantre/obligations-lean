import Audit.BookReleaseService
namespace Obligations.Audit.BookRecourse
open IndependentGuarantee IndependentGuarantee.Cover
variable {K P : Type}

structure Line where
  paid : Nat
  conforms : Nat
  approved : Nat
  expected : Nat

def base (x : Line) := min x.paid x.conforms
def extra (x : Line) := x.paid - base x
def floor (x : Line) := min x.paid x.approved - base x

def covered (proper : Share) (limit : Nat) (x : Line) :=
  let r : Rules := {proper := proper,irregular := .upTo limit}
  let parts := r.performance x.paid x.conforms x.approved
  parts.proper + parts.byAgreement + parts.byConsent

theorem formula (proper : Share) (limit : Nat) (x : Line) :
    covered proper limit x = proper.amount (base x) + max (floor x) (min limit (extra x)) := by
  simp only [covered,Rules.performance,base,extra,floor,Share.amount]
  omega

def own (proper : Share) (x : Line) := proper.amount (base x)
def target (proper : Share) (x : Line) := x.expected - own proper x

def valid (proper : Share) (x : Line) :=
  own proper x + floor x ≤ x.expected ∧ x.expected ≤ own proper x + extra x

def least (proper : Share) (x : Line) :=
  if floor x < target proper x then target proper x else 0

def allows (proper : Share) (x : Line) (limit : Nat) :=
  target proper x < extra x → limit ≤ target proper x

theorem row (proper : Share) (x : Line) (limit : Nat) :
    covered proper limit x = x.expected ↔
      valid proper x ∧ least proper x ≤ limit ∧ allows proper x limit := by
  have bound : floor x ≤ extra x := by unfold floor extra; omega
  rw [formula]
  unfold valid least allows target own
  split <;> omega

end Obligations.Audit.BookRecourse
