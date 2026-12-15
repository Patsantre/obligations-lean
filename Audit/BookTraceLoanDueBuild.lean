import Audit.BookTraceLoanDueLoaded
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

theorem can_scan (bs : List Tranche) (r : Acc) (each : ∀ b ∈ bs, ∃ a, l.slice b day = .ok a) :
    ∃ v, scanSlices l day bs r = .ok v := by
  induction bs generalizing r with
  | nil => exact ⟨r,rfl⟩
  | cons b bs ih =>
    obtain ⟨a,e⟩ := each b (by simp)
    obtain ⟨v,p⟩ := ih (addSlice r a) (fun t ht => each t (List.mem_cons_of_mem _ ht))
    refine ⟨v,?_⟩
    unfold scanSlices
    rw [List.forIn_cons]
    simp only [e]
    exact p

theorem can_evaluate (h : Shape l day m)
    (simple : ∀ b ∈ l.tranches, b.change = none ∧ b.interestThrough = 0)
    (valid : checkLoan l = .ok ()) (pass : (effective l day).check = .ok ()) :
    ∃ o, Replay.evaluate ⟨l,day,d⟩ = .ok o := by
  obtain ⟨v,scan⟩ := can_scan l day l.tranches zero fun b mem =>
    slice_ok l day m b (simple b mem).1 (simple b mem).2 h.cut h.free
  obtain ⟨a,b⟩ := scanned l day m h l.tranches (fun t mem => (simple t mem).1) zero v scan
  simp only [zero,Nat.zero_add] at a b
  simp only [Replay.evaluate,claims_impl,valid,scan,Net.finish,h.standing,bne_self_eq_false,
    Bool.false_eq_true,if_false,a,b,bind,Except.bind,pure,Except.pure,assess_principal _ _ _ _ pass]
  by_cases same : upperTotal l day m (included l day m l.tranches) =
      lowerTotal l day m (included l day m l.tranches) <;>
    simp only [Amounts.mk.injEq,same,and_self,false_and,if_false,if_true,
      Except.mapError,read_money] <;> exact ⟨_,rfl⟩

variable (out : PostedPayments String Party) (c : Contract)

theorem can_report (active : m.day ≤ day) (ok : loadLoan out c = .ok l)
    (parts : c.validParts = true) :
    ∃ o, computeReport out c m day d = .ok o := by
  let u := prepare out c m l
  obtain ⟨free,succession,bs⟩ := loaded l out c ok
  have shape : Shape u day m := by
    refine ⟨active,rfl,?_,free,?_⟩
    · intro f mem
      obtain ⟨i,_,rfl⟩ := List.mem_map.mp (show f ∈ c.actions.map (precise out) from mem)
      rfl
    change (l.succession.atDay l.originalDebtor day).standing = _
    rw [succession]
    rfl
  have simple (b) (mem : b ∈ u.tranches) : b.change = none ∧ b.interestThrough = 0 := by
    change b ∈ l.tranches at mem
    rw [bs] at mem
    obtain ⟨i,_,rfl⟩ := List.mem_map.mp mem
    exact ⟨rfl,rfl⟩
  have valid := validated l out c ok
  obtain ⟨terms,debtor⟩ := checked l valid
  have pass : (effective u day).check = .ok () := by
    change (effective l day).check = .ok ()
    unfold effective
    rw [succession]
    change ({l.terms with debtor := l.originalDebtor} : Terms String Party).check = _
    rw [debtor]
    exact terms
  obtain ⟨o,good⟩ := can_evaluate u day m d shape simple valid pass
  simp only [Replay.evaluate] at good
  cases claims : u.claims day d with
  | error err => simp [claims,Except.mapError,bind,Except.bind] at good
  | ok x =>
    simp only [claims,Except.mapError,bind,Except.bind] at good
    exact ⟨⟨_,_,_,_,o⟩,(report_exact ..).mpr ⟨parts,l,x,ok,claims,good,rfl,rfl,rfl,rfl⟩⟩
end Due
end Capital
end OriginTrace
end Obligations.Audit.BookFill.Intake
