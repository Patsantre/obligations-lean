import Audit.ActPaymentRows

namespace Obligations.Audit.ActPayments
open Consistency Composition ArchiveCalendar ArchiveChanges ArchivePeriods ArchiveAdjustment
open CourtAwardParagraphs CourtArchiveRealization CourtCappedHistory Damages
open SettlementPaths (Date)
open Surety (Moment)
variable {K P T : Type} [DecidableEq K] [DecidableEq P]


def cash (x : Option Amounts) := (x.map Amounts.cash).getD 0

def follows (d : Observation) (x y : Option Amounts) :=
  cash x ≤ cash y → RevisedBalances.reconciled (date d) (cash x) (cash y - cash x)
    (x.map Amounts.opening) (y.map Amounts.opening) (ledger x) (ledger y)

variable (s : Source K P) (es : List (Entry K P)) (dates : T → Observation)
  (ok : Ready s es dates) (o : Option K → Outcome) (w : Realizes s es dates o)


def Realization (r : T → Option Amounts) :=
  Realizes s es dates o ∧ rows s es dates o r ∧
  ∀ t u, follows (dates u) (r t) (r u)

theorem extend : Realizes s es dates o ↔ ∃ r, Realization s es dates o r := by
  constructor
  · intro real
    obtain ⟨r,h⟩ := assemble s es dates ok o real
    refine ⟨r,real,h,?_⟩
    intro t u le
    have e := RevisedBalances.reconcile (date (dates u)) (clock _ _ (ok.2.2 u))
      (cash (r t)) (cash (r u) - cash (r t)) ((r t).map Amounts.opening) ((r u).map Amounts.opening)
    rw [Nat.add_sub_of_le le] at e
    exact e
  · rintro ⟨_,h⟩
    exact h.1

theorem simultaneous : ∃ f r, Realization s es dates f r :=
  ⟨_,(extend _ _ _ ok _).mp (ArchivePeriods.simultaneous _ _ _ ok)⟩

variable (claims : T → ArchiveStatements.Claim)

def Joint := ∃ f r, Realization s es dates f r ∧ ∀ t,
  let d := dates t
  let x := f (key es d.known)
  claims t x.choice (x.balances d.cut d.known)

theorem joint_iff : Joint s es dates claims ↔ ArchivePeriods.Joint s es dates claims := by
  constructor
  · rintro ⟨f,_,h,w⟩
    exact ⟨f,h.1,w⟩
  · rintro ⟨f,h,w⟩
    obtain ⟨r,p⟩ := (extend _ _ _ ok f).mp h
    exact ⟨f,r,p,w⟩

end Obligations.Audit.ActPayments
