import Audit.BookTraceLoanNetClaims
namespace Obligations.Audit.BookFill.Intake
open Consistency Composition Paragraphs ParagraphSources RegistryIdentity BookReadings BookChronology
open BookSuretyPayment
open Surety (Moment ConsecutivePayments PostedPayments)
variable {Id Party : Type} [DecidableEq Id] [DecidableEq Party]

namespace OriginTrace
open Origin Versions
variable {Bank : Type} [DecidableEq Bank] (z : Packet Party Bank)
set_option maxHeartbeats 800000
set_option maxRecDepth 8192


namespace Capital
open Surety.Deadline Surety.Lifecycle

namespace Net
open Surety BookBands Linked
variable (l : Loan String Party) (day : Nat) (m : Moment) (bs : List Tranche)

variable (d : DemandFacts) (cap : Nat)
local notation "firm" => lowerTotal l day m l.tranches
local notation "possible" => upperTotal l day m l.tranches

def assessed (n : Nat) := assess l day d ⟨n,0⟩ = .ok (min cap n)

theorem read_money (claim : Option (Obligation Party Nat)) (n u : Nat) (s : Change.Standing) :
    readOutcome ⟨claim,Money.paymentDuty l.terms.surety l.creditor id n,u,s⟩ = .ok ⟨n,u⟩ := by
  by_cases e : n = 0
  · subst n; rfl
  simp [Money.paymentDuty,e,readOutcome]

theorem evaluate_exact
    (validLoan : checkLoan l = .ok ())
    (standing : (l.succession.atDay l.originalDebtor day).standing = .continues)
    (parts : partsAgree l day m l.tranches)
    (a : assessed l day d cap firm) (b : assessed l day d cap possible) :
    Replay.evaluate ⟨l,day,d⟩ = .ok ⟨min cap firm,min cap possible - min cap firm⟩ := by
  obtain ⟨main,eq⟩ := scan_exact l day m l.tranches parts zero
  simp only [zero,Nat.zero_add] at eq
  unfold assessed at a b
  simp only [Replay.evaluate,claims_impl,validLoan,zero,bind,Except.bind,eq,finish,standing,
    bne_self_eq_false,Bool.false_eq_true,if_false,pure,Except.pure,a]
  by_cases e : possible = firm
  · rw [e]
    simp only [if_true,Except.mapError,bind,Except.bind,pure,Except.pure]
    apply read_money
  · simp only [Amounts.mk.injEq,e,false_and,if_false,b,Except.mapError,bind,Except.bind,pure,Except.pure]
    apply read_money
end Net

end Capital
end OriginTrace
end Obligations.Audit.BookFill.Intake
