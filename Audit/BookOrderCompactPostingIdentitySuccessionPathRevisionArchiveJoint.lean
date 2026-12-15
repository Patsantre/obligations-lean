import Audit.BookOrderCompactPostingIdentitySuccessionPathRevisionArchiveEvidence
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
namespace Revision
namespace Archive
variable (files : J → Dossier P B)
  {R : Type} (watch : Q → Entry J) (eqs : R → Equation J)
variable [DecidableEq J] (js : List J) (qs : List Q) (es : List R)
variable (old new : Snapshot P) (kind : DebtId → ClaimTransfer.Character) (docs : List (Deed P))
variable (prior revised : List (Demand P))
local notation "beforeBook" => expanded kind docs old
local notation "afterBook" => expanded kind docs new
local notation "derivedReg" => registry old new kind docs

def complete (f : Source files → String) (xs : List Adjustment) :=
  covered old new docs ∧ histories kind docs old ∧ histories kind docs new ∧
  ∃ reg plan, assembled old new kind docs reg ∧
    coherent files watch eqs js qs es beforeBook afterBook reg plan prior revised f xs

theorem shared105 (f : Source files → String) (xs : List Adjustment)
    (ok : complete files watch eqs js qs es old new kind docs prior revised f xs) :
    ∃ vs : J → List (Voucher P), (∀ j, realizations (files j) (vs j)) ∧
      (∀ i, check (eqs i) (fun j => answer (vs j)) = true) ∧
      ∃ a b, pinned (returns files f js) watch (point files f) vs a ∧
        pinned (returns files f js) watch (point files f) vs b ∧
        outstandingAll a prior ∧ outstandingAll b revised ∧
        unspentAt docs old a ∧ unspentAt docs new b ∧
        ∀ d ∈ docs, new.input.seen.before (date d) = false → ∀ i, inside (scope d) i →
          ¬a (key d) (date d) i ∨ ¬b (key d) (date d) i := by
  obtain ⟨cov,k,l,reg,plan,_,x,y,⟨_,u⟩,⟨_,v⟩,_,r,s,_,_,_,_,_,vs,p,t,⟨a,g,c⟩,⟨b,h,e⟩⟩ := ok
  have left := protectedAll kind docs old _ _ _ a _ k c
  have right := protectedAll kind docs new _ _ _ b _ l e
  refine ⟨vs,p,t,a,b,g,h,(fun q w => protectedClaim _ _ _ _ u w a _ c),
    (fun q w => protectedClaim _ _ _ _ v w b _ e),left,right,?_⟩
  intro d m active i part
  exact (cov d m active).elim (fun w => .inl (left d m w i part))
    (fun w => .inr (right d m w i part))

def inspect : Except Issue Bool := do
  if !(indexed old new docs && coverage old new docs) then return false
  let a ← checkBook kind docs old
  let b ← checkBook kind docs new
  return a && b

theorem inspect_exact : inspect old new kind docs = .ok true ↔
    indexed old new docs = true ∧ covered old new docs ∧ histories kind docs old ∧ histories kind docs new := by
  rw [← coverage_exact,← history_exact,← history_exact]
  by_cases e : (indexed old new docs && coverage old new docs) = true
  · obtain ⟨x,y⟩ := Bool.and_eq_true _ _ |>.mp e
    cases a : checkBook kind docs old <;> cases b : checkBook kind docs new <;>
      simp [inspect,x,y,a,b,bind,Except.bind,pure,Except.pure]
  cases x : indexed old new docs <;> cases y : coverage old new docs <;>
    simp [inspect,x,y,bind,Except.bind,pure,Except.pure] at e ⊢

variable [DecidableEq (Source files)]
def evaluate : Except Issue (Option (List Adjustment × List (Source files → String))) := do
  let ok ← inspect old new kind docs
  if ok then automatic files watch eqs js qs es beforeBook afterBook derivedReg prior revised
  else return none

theorem evaluate105 (cj : ∀ j, j ∈ js) (cq : ∀ q, q ∈ qs) (ce : ∀ i, i ∈ es)
    (f : Source files → String) (xs : List Adjustment) :
    (∃ fs, evaluate files watch eqs js qs es old new kind docs prior revised = .ok (some (xs,fs)) ∧ f ∈ fs) ↔
      complete files watch eqs js qs es old new kind docs prior revised f xs := by
  constructor
  · rintro ⟨fs,w,m⟩
    cases e : inspect old new kind docs with
    | error => simp [evaluate,e,bind,Except.bind] at w
    | ok b =>
      cases b
      · simp [evaluate,e,bind,Except.bind,pure,Except.pure] at w
      simp only [evaluate,e,bind,Except.bind,if_true] at w
      obtain ⟨a,c,l,r⟩ := (inspect_exact ..).mp e
      obtain ⟨plan,h⟩ := (automatic105 _ _ _ _ _ _ _ _ _ _ _ cj cq ce f xs).mp ⟨fs,w,m⟩
      exact ⟨c,l,r,_,plan,(assembled_exact ..).mpr ⟨a,rfl⟩,h⟩
  rintro ⟨c,l,r,reg,plan,h,k⟩
  obtain ⟨a,rfl⟩ := (assembled_exact ..).mp h
  have e := (inspect_exact ..).mpr ⟨a,c,l,r⟩
  simp only [evaluate,e,bind,Except.bind,if_true]
  exact (automatic105 _ _ _ _ _ _ _ _ _ _ _ cj cq ce f xs).mpr ⟨plan,k⟩

end Archive
end Revision
end Path
end Succession
end IdentityCheck
end Posting
end History
end Obligations.Audit.FiniteConsistency
