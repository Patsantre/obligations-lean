import Audit.ChoicePartialHolders

namespace Obligations.Audit.ChoiceDatedHolders
open ChoiceBalanceTransfer ChoicePartialPriority ChoicePartialHolders Consistency
open Subsidiary (Portion)

inductive Decision where
  | outsideCut | supported (order : PriorityVersion) | incompatible
  | sameMoment (numericalOrders : List PriorityVersion)
  deriving DecidableEq

variable (a : Assessment (ChoiceOfferFamily.File P A) Unit) (d e : Deal K P)

def withinCut :=
  a.cut.before d.effective = true ∧ a.cut.before e.effective = true ∧
  a.knownThrough.before d.effective = false ∧ a.knownThrough.before e.effective = false

instance : Decidable (withinCut a d e) := by unfold withinCut; infer_instance

def compare (received : Bool) (other : Nat) (facts : PaymentDirectionConsistency.Facts) (b : Balances) :=
  if ¬ withinCut a d e then Decision.outsideCut
  else if d.effective.before e.effective then
    if check a d e received other facts b then .supported .firstEarlier else .incompatible
  else if e.effective.before d.effective then
    if check a e d received other facts b.swapped then .supported .secondEarlier else .incompatible
  else .sameMoment (orders a d e received other facts b)

private theorem clocks (x y : Surety.Moment) : x.before y = false ∧ y.before x = false ↔ x = y := by
  cases x; cases y
  simp [Surety.Moment.before]
  omega

theorem same_moment_exact (received : Bool) (other : Nat) (facts : PaymentDirectionConsistency.Facts)
    (b : Balances) (xs : List PriorityVersion) :
    compare a d e received other facts b = .sameMoment xs ↔
      withinCut a d e ∧ d.effective = e.effective ∧ orders a d e received other facts b = xs := by
  by_cases cut : withinCut a d e
  · have eq := clocks d.effective e.effective
    cases l : d.effective.before e.effective <;> cases r : e.effective.before d.effective <;>
      cases c : check a d e received other facts b <;> cases s : check a e d received other facts b.swapped <;>
      simp_all [compare]
  · simp [compare,cut]

theorem supported_exact (valid : ChoiceOfferFamily.domain a) (received : Bool) (other : Nat)
    (facts : PaymentDirectionConsistency.Facts) (b : Balances) (order : PriorityVersion) :
    compare a d e received other facts b = .supported order ↔
      withinCut a d e ∧
      let (earlier,later,observed) := match order with
        | .firstEarlier => (d,e,b)
        | .secondEarlier => (e,d,b.swapped)
      earlier.effective.before later.effective = true ∧
      ∃ n, ChoiceDirectionBalance.reachable a received other facts n ∧
        ∃ p q, fits p n (min earlier.amount n) ∧ fits q n (min later.amount n) ∧
          distribute n earlier.amount later.amount (p.covered [q]) = observed := by
  have asymmetric : ¬ (d.effective.before e.effective = true ∧ e.effective.before d.effective = true) := by
    simp [Surety.Moment.before]; omega
  cases order <;> simp only
  all_goals rw [← check_exact _ _ _ valid]
  all_goals
    by_cases cut : withinCut a d e
    · cases l : d.effective.before e.effective <;> cases r : e.effective.before d.effective <;>
        cases c : check a d e received other facts b <;> cases s : check a e d received other facts b.swapped <;>
        simp_all [compare]
    · simp [compare,cut]

/-- The arithmetic decision for a positive balance is realized by the
registered transfer model for each effective disposition. -/
theorem dated_transfers [DecidableEq K] [DecidableEq P]
    (valid : ChoiceOfferFamily.domain a) (ok : consistent a d e) (received : Bool)
    (other : Nat) (facts : PaymentDirectionConsistency.Facts) (b : Balances)
    (active : b.first ≠ 0) (pass : compare a d e received other facts b = .supported .firstEarlier) :
    ∃ n, ChoiceDirectionBalance.reachable a received other facts n ∧
      Composition.Witness ClaimTransferConsistency.model (atTransfer a d n)
        ⟨d.buyer,b.first,n-b.first,0,0⟩ ∧
      ((b.second = 0 ∧ b.retained = n-b.first) ∨ (0 < b.second ∧
        Composition.Witness ClaimTransferConsistency.model (atTransfer a {e with amount := b.second} (n-b.first))
          ⟨e.buyer,b.second,b.retained,0,0⟩)) := by
  obtain ⟨_,_,n,live,p,q,hp,hq,eq⟩ := (supported_exact a d e valid received other facts b _).mp pass
  subst b
  have pos : 0 < n := by
    change min d.amount n ≠ 0 at active
    omega
  have result := two_transfers a d e ok n pos p q hp hq
  exact ⟨n,live,result.1,result.2.2⟩

private def sample (first second : Surety.Moment) := compare
  {exampleAssessment 60 with knownThrough := ⟨9,0⟩}
  (⟨1,2,3,50,.ordinary,first⟩ : Deal Nat Nat) ⟨1,4,5,40,.ordinary,second⟩ true 100
  ⟨.dated 4 4,.unsecured,.unsecured,fun _ => false,.absent⟩

example : sample ⟨7,1⟩ ⟨7,2⟩ ⟨50,10,10⟩ = .supported .firstEarlier ∧
    sample ⟨7,2⟩ ⟨7,1⟩ ⟨50,10,10⟩ = .incompatible ∧
    sample ⟨7,1⟩ ⟨7,1⟩ ⟨50,10,10⟩ = .sameMoment [.firstEarlier] ∧
    sample ⟨7,1⟩ ⟨7,1⟩ ⟨50,40,10⟩ = .sameMoment [.firstEarlier,.secondEarlier] ∧
    sample ⟨7,1⟩ ⟨10,0⟩ ⟨50,10,10⟩ = .outsideCut := ⟨rfl,rfl,rfl,rfl,rfl⟩

end Obligations.Audit.ChoiceDatedHolders
