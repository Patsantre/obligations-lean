import Audit.BookTraceLoanNetPrincipal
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

namespace Due
open Surety Surety.Change BookBands Linked
variable (l : Loan String Party) (day : Nat) (m : Moment)

def principalOnly := ∀ f ∈ l.filings, f.component = .principal

theorem no_interest (active : m.day ≤ day) (onlyP : principalOnly l)
    (t : Terms String Party) (k : String) (i : Nat) (b : Band) (w : Window) :
    protection t k i .interest b w day l.filings (some m) = ⟨0,0⟩ := by
  have noneAt (c : Bool) :
      BookBands.count (protectedUnit t k i .interest w day (some m) l.filings b c) b.past = 0 := by
    rw [← empty_count b.past]
    apply congr_count
    intro n _
    refine iff_false_intro ?_
    rintro ⟨_,_,h|⟨f,mem,adm,_⟩⟩
    · simp [Option.any,active] at h
    · simp [admitted,onlyP f mem] at adm
  have h := upper_count t k i .interest w day (some m) l.filings b
  rw [noneAt] at h
  generalize protection t k i .interest b w day l.filings (some m) = p at *
  cases p
  simp at h
  simp only [Protected.mk.injEq]
  omega

def mature (b : Tranche) :=
  let atCut := min day m.day
  let due := (reading b.initial b.change atCut atCut).dueDates b.acceleration atCut
  !(atCut < l.opened.serial || !due.debtor.any (· ≤ atCut)) &&
  !(atCut < l.signed.serial || !due.surety.any (· < atCut))

def principal (b : Tranche) := if mature l day m b then detailedPart l day m b else Protected.mk 0 0

theorem slice_result (active : m.day ≤ day) (cut : l.endEvent = .debtorLiquidated m)
    (onlyP : principalOnly l) (free : l.refusals = [])
    (standing : (l.succession.atDay l.originalDebtor day).standing = .continues)
    (b : Tranche) (simple : b.change = none) (a : Slice) (ok : l.slice b day = .ok a) :
    a.confirmed = ⟨(principal l day m b).confirmed,0⟩ ∧
    a.unresolved = ⟨(principal l day m b).undecided,0⟩ := by
  simp only [Loan.slice,cut,simple,Option.elim,free,standing,no_interest l day m active onlyP,
    List.forIn_nil,bne_self_eq_false,Bool.false_eq_true,if_false,bind,Except.bind,pure,Except.pure] at ok
  split at ok
  · rename_i h
    cases ok
    simp [principal,mature,simple,h]
  rename_i h
  split at ok
  · contradiction
  split at ok
  · rename_i g
    cases ok
    simp [principal,mature,simple,g]
  rename_i g
  split at ok
  · contradiction
  split at ok
  · contradiction
  cases ok
  have yes : mature l day m b = true := by
    simp only [mature,simple,Bool.and_eq_true,Bool.not_eq_true']
    exact ⟨by simpa using h,by simpa using g⟩
  simp only [principal,yes,if_true,detailedPart,Linked.balance,simple]
  exact ⟨rfl,rfl⟩

end Due
end Capital
end OriginTrace
end Obligations.Audit.BookFill.Intake
