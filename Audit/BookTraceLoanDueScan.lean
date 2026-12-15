import Audit.BookTraceLoanDueSlice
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

open Net
variable (d : DemandFacts)

structure Shape : Prop where
  active : m.day ≤ day
  cut : l.endEvent = .debtorLiquidated m
  onlyP : principalOnly l
  free : l.refusals = []
  standing : (l.succession.atDay l.originalDebtor day).standing = .continues

def included (bs : List Tranche) := bs.filter (mature l day m)

theorem scanned (h : Shape l day m) (bs : List Tranche) (simple : ∀ b ∈ bs, b.change = none)
    (r v : Acc) (ok : scanSlices l day bs r = .ok v) :
    v.1 = ⟨r.1.principal + lowerTotal l day m (included l day m bs),r.1.interest⟩ ∧
    v.2.2 = ⟨r.2.2.principal + upperTotal l day m (included l day m bs),r.2.2.interest⟩ := by
  induction bs generalizing r with
  | nil =>
    change Except.ok r = Except.ok v at ok
    cases ok
    exact ⟨rfl,rfl⟩
  | cons b bs ih =>
    unfold scanSlices at ok
    rw [List.forIn_cons] at ok
    cases e : l.slice b day with
    | error err => simp [e,bind,Except.bind] at ok
    | ok a =>
      simp only [e] at ok
      obtain ⟨firm,extra⟩ := slice_result l day m h.active h.cut h.onlyP h.free h.standing
        b (simple b (by simp)) a e
      have recEq := ih (fun t ht => simple t (List.mem_cons_of_mem _ ht)) (addSlice r a) ok
      cases g : mature l day m b <;>
        simpa [included,List.filter,principal,addSlice,firm,extra,g,lowerTotal,upperTotal,
          cost,upper,Nat.add_assoc] using recEq

def payable (n : Nat) := clamp (l.terms.remainingLimit day (l.ledger.map Posting.receipt))
  (gross (effective l day) l.key l.creditor day d n)

theorem ordered (i k : Nat) (h : i ≤ k) : payable l day d i ≤ payable l day d k := by
  unfold payable clamp Net.gross
  cases l.terms.remainingLimit day (l.ledger.map Posting.receipt) <;>
    simp only [Option.elim] <;> split <;> omega

theorem assess_ok (n k : Nat) (ok : assess l day d ⟨n,0⟩ = .ok k) :
    (effective l day).check = .ok () := by
  cases e : (effective l day).check with
  | ok x => rfl
  | error why =>
    have bad : assess l day d ⟨n,0⟩ = .error (.surety why) :=
      congrArg (Except.mapError Problem.surety) (Terms.invalidAmount (effective l day) day
        [principalDebt (effective l day) l.key l.creditor day (l.ledger.map Posting.receipt) d n]
        (l.ledger.map Posting.receipt) none none why e)
    rw [bad] at ok
    contradiction
end Due
end Capital
end OriginTrace
end Obligations.Audit.BookFill.Intake
