import Audit.BookSynallagmaTests
namespace Obligations.Audit.BookAccessory
open Security
variable {K P W : Type} [DecidableEq K] {n : Nat}

inductive FunctionKind where
  | asset | personal | incentive | unclassified
  deriving DecidableEq

/-- Predominant role only. Mixed functions are not excluded. -/
def role : Method → FunctionKind
  | .pledge | .retention | .securityPayment => .asset
  | .surety | .independentGuarantee => .personal
  | .penalty | .earnest => .incentive
  | .other .. => .unclassified

def amount (i : Instrument K) (p : Position K P) :=
  i.principalLimit.elim p.balance (min p.balance)

theorem collateral (i : Instrument K) (p : Position K P) (b : Basis) (k : Nat) :
    i.backing p = .accessory b k ↔ i.recognizes p.id p.basis = true ∧
      i.method ≠ .independentGuarantee ∧ p.basis = b ∧
      0 < k ∧ amount i p = k := by
  by_cases eq : i.method = .independentGuarantee <;>
    cases e : i.recognizes p.id p.basis <;> simp [Instrument.backing,eq,e,amount]
  cases i.principalLimit <;> simp [Option.elim] <;> split <;> simp_all <;> intros <;> omega

theorem closed (i : Instrument K) (p : Position K P) (z : p.balance = 0) :
    i.backing p = if i.recognizes p.id p.basis ∧ i.method = .independentGuarantee
      then .independentTerms else .absent := by
  cases h : i.recognizes p.id p.basis <;> cases t : i.principalLimit <;>
    simp [Instrument.backing,h,z,t,Option.elim]

theorem restitution (a : Installments K P) (cal : PerformanceTerm.Calendar)
    (term : PerformanceTerm.Term) (day : Nat) (i : Instrument K) (k : Nat) :
    let p := loanPosition a (.invalid term) cal day
    p.basis = .restitution ∧ p.balance = (a.position day).balance ∧
    (i.backing p = .accessory .restitution k ↔
      i.effective = true ∧ i.securedId = a.id ∧
      (i.method ≠ .penalty ∨ i.penaltyAgreedForRestitution = true) ∧
      i.method ≠ .independentGuarantee ∧ 0 < k ∧ amount i (a.position day) = k) := by
  refine ⟨rfl,rfl,?_⟩
  rw [collateral]
  simp [loanPosition,Instrument.recognizes,Installments.position,
    Installments.positionAfterReturns,amount,and_assoc]

theorem mortgage (p : Position K P) (required certified : Bool) :
    let i : Instrument K := ⟨p.id,.pledge,mortgageForm true required certified,none,false,true⟩
    i.backing p = .absent ↔ p.balance = 0 ∨ (required = true ∧ certified = false) := by
  cases required <;> cases certified <;>
    simp [Instrument.backing,Instrument.recognizes,mortgageForm,Option.elim]

end Obligations.Audit.BookAccessory
