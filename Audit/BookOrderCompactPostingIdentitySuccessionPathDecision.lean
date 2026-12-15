import Audit.BookOrderCompactPostingIdentitySuccessionPathDocuments
namespace Obligations.Audit.FiniteConsistency
open BookFill BookFill.Sales BookFill.Sales.Timed BookFill.Sales.Timed.OrderAudit
open Timeline Timeline.Slices Timeline.Slices.Vouchers
open FromForm FromForm.Common FromForm.Common.Union.Calendar
open FromForm.Common.Union.Calendar.Court FromForm.Common.Union.Calendar.Court.Recovered

variable {P B J Q : Type} [DecidableEq P] [DecidableEq B]
open Surety (Moment)
open Subsidiary (Portion)
open PortionPartitionConsistency
namespace History
namespace Posting
open Refunds
namespace IdentityCheck
namespace Succession
namespace Path

variable (a : DebtAssumption.Agreement String P) (facts : DebtAssumption.Facts String P)
  (t seen : Moment) (x : Portion)

def readDebt : Except Failure (Step P) :=
  match a.decide facts t seen with
  | .error e => .error (.assumption e)
  | .ok d =>
    if d.finding ≠ .transferred then .error (.noTransfer d.finding)
    else match d.agreed with
      | none => .error .dateMismatch
      | some signed =>
        if d.effective = some t then .ok (replace a signed t x d.mode)
        else .error .dateMismatch

def approved (s : Step P) :=
  ∃ d, a.decide facts t seen = .ok d ∧ d.finding = .transferred ∧
    ∃ signed, d.agreed = some signed ∧ d.effective = some t ∧ replace a signed t x d.mode = s

theorem debt_exact (s : Step P) : readDebt a facts t seen x = .ok s ↔ approved a facts t seen x s := by
  cases h : a.decide facts t seen with
  | error e => simp [readDebt,h,approved]
  | ok d =>
    by_cases f : d.finding = .transferred
    · cases k : d.agreed with
      | none => simp [readDebt,h,approved,f,k]
      | some signed =>
        by_cases e : d.effective = some t <;> simp [readDebt,h,approved,f,k,e]
    simp [readDebt,h,approved,f]

namespace Change
variable (j : Change P)
def separateFrom :=
  j.retained ≠ a.ref.original ∧ j.retained ≠ a.ref.incoming ∧ j.retained ≠ a.ref.creditor

instance : Decidable (j.separateFrom a) := by unfold separateFrom; infer_instance

def step (signed : Moment) : Step P :=
  let r := a.ref
  ⟨(r.contract,r.debt),x,signed,t,⟨j.pair r.original,r.creditor⟩,⟨j.pair r.incoming,r.creditor⟩⟩

def read : Except Failure (Step P) :=
  if ¬ j.separateFrom a then .error .conflictingParty
  else match a.decide facts t seen with
  | .error e => .error (.assumption e)
  | .ok d =>
    if d.finding ≠ .transferred then .error (.noTransfer d.finding)
    else if d.mode ≠ .replacement then .error .notReplacement
    else match d.agreed with
      | none => .error .dateMismatch
      | some signed =>
        if d.effective = some t then .ok (j.step a t x signed)
        else .error .dateMismatch

def justified (s : Step P) :=
  j.separateFrom a ∧ ∃ d, a.decide facts t seen = .ok d ∧ d.finding = .transferred ∧
    d.mode = .replacement ∧ ∃ signed, d.agreed = some signed ∧ d.effective = some t ∧
      j.step a t x signed = s

theorem exactRead (s : Step P) :
    j.read a facts t seen x = .ok s ↔ j.justified a facts t seen x s := by
  by_cases k : j.separateFrom a
  · cases h : a.decide facts t seen with
    | error => simp [read,justified,h,k]
    | ok d =>
      by_cases f : d.finding = .transferred
      · by_cases m : d.mode = .replacement
        · cases u : d.agreed <;> by_cases e : d.effective = some t <;>
            simp [read,justified,h,k,f,m,u,e]
        simp [read,justified,h,k,f,m]
      simp [read,justified,h,k,f]
  simp [read,justified,k]

end Change

variable (ch : ClaimTransfer.Character)
def readDeed (d : Deed P) : Except Failure (Step P) :=
  match d with
  | .substitute j ag f stamp part => j.read ag f stamp seen part
  | .jointSale j => j.read ch
  | .assign k p terms part => readTitle ch k p terms part
  | .assume ag f stamp part => readDebt ag f stamp seen part

def proven (d : Deed P) (s : Step P) : Prop :=
  match d with
  | .substitute j ag f stamp part => j.justified ag f stamp seen part s
  | .jointSale j => j.justified ch s
  | .assign k p terms part =>
    terms.edition = ClaimTransfer.Edition.book2016 ∧ p.move.toParty ≠ p.move.debtor ∧
      ∃ finding : ClaimTransfer.Finding, p.atTime (claim ch p part) terms p.move.effective = .ok finding ∧
        finding.passes = true ∧ transfer k p part = s
  | .assume ag f stamp part => approved ag f stamp seen part s

theorem read_exact (d : Deed P) (s : Step P) :
    readDeed seen ch d = .ok s ↔ proven seen ch d s := by
  cases d
  · exact title_exact ..
  · exact debt_exact ..
  · exact JointSale.exactRead ..
  exact Change.exactRead ..

theorem recorded (d : Deed P) (s : Step P) (h : proven seen ch d s) :
    s.effective = date d ∧ s.part = scope d := by
  cases d with
  | assign => obtain ⟨_,_,_,_,_,rfl⟩ := h; exact ⟨rfl,rfl⟩
  | assume => obtain ⟨_,_,_,_,_,_,rfl⟩ := h; exact ⟨rfl,rfl⟩
  | jointSale j =>
    obtain ⟨_,_,_,rfl⟩ := h
    exact ⟨rfl,rfl⟩
  | substitute =>
    obtain ⟨_,_,_,_,_,_,_,_,rfl⟩ := h
    exact ⟨rfl,rfl⟩

end Path
end Succession
end IdentityCheck
end Posting
end History
end Obligations.Audit.FiniteConsistency
