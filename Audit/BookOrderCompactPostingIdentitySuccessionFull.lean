import Audit.BookOrderCompactPostingIdentitySuccessionExpanded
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
variable (files : J → Dossier P B)
  {R : Type} (watch : Q → Entry J) (eqs : R → Equation J)
variable [DecidableEq J] (js : List J) (qs : List Q) (es : List R)

variable (old new : Snapshot P)


variable (reg : Register P) (prior revised : List (Demand P))
variable (points : List (Demand P) → List (Demand P))

def matched (f : Source files → String) (xs : List Adjustment) :=
  ∃ x y, aligned reg old (points prior) x ∧ aligned reg new (points revised) y ∧
    compatibleClaims files watch eqs js qs es (expandedBook old x) (expandedBook new y)
      reg prior revised f xs

variable [DecidableEq (Source files)]
def searchAt : Except Issue (Option (List Adjustment × List (Source files → String))) := do
  let x ← expandAll reg old (points prior)
  let y ← expandAll reg new (points revised)
  if x.2 && y.2 then
    (searchAll files watch eqs js qs es (expandedBook old x.1) (expandedBook new y.1)
      reg prior revised).map some
  else return none

theorem at105 (cj : ∀ j, j ∈ js) (cq : ∀ q, q ∈ qs) (ce : ∀ i, i ∈ es)
    (f : Source files → String) (xs : List Adjustment) :
    (∃ fs, searchAt files watch eqs js qs es old new reg prior revised points = .ok (some (xs,fs)) ∧ f ∈ fs) ↔
      matched files watch eqs js qs es old new reg prior revised points f xs := by
  constructor
  · rintro ⟨fs,h,k⟩
    cases a : expandAll reg old (points prior) with
    | error err => simp [searchAt,a,bind,Except.bind] at h
    | ok x =>
      cases b : expandAll reg new (points revised) with
      | error err => simp [searchAt,a,b,bind,Except.bind] at h
      | ok y =>
        rcases x with ⟨x,i⟩
        rcases y with ⟨y,j⟩
        cases i <;> cases j <;> simp [searchAt,a,b,bind,Except.bind,pure,Except.pure] at h
        refine ⟨x,y,(expanded_exact ..).mp a,(expanded_exact ..).mp b,
          (joint105 _ _ _ _ _ _ _ _ _ _ _ cj cq ce f xs).mp ⟨fs,?_,k⟩⟩
        cases e : searchAll files watch eqs js qs es (expandedBook old x) (expandedBook new y)
            reg prior revised <;> simp [e,Except.map] at h
        exact congrArg Except.ok h
  rintro ⟨x,y,a,b,u⟩
  obtain ⟨fs,e,k⟩ := (joint105 _ _ _ _ _ _ _ _ _ _ _ cj cq ce f xs).mpr u
  exact ⟨fs,by simp [searchAt,(expanded_exact ..).mpr a,(expanded_exact ..).mpr b,
    bind,Except.bind,e,Except.map],k⟩

def fullSearch := searchAt files watch eqs js qs es old new reg prior revised id

def reconciled := matched files watch eqs js qs es old new reg prior revised id

theorem full105 (cj : ∀ j, j ∈ js) (cq : ∀ q, q ∈ qs) (ce : ∀ i, i ∈ es)
    (f : Source files → String) (xs : List Adjustment) :
    (∃ fs, fullSearch files watch eqs js qs es old new reg prior revised = .ok (some (xs,fs)) ∧ f ∈ fs) ↔
      reconciled files watch eqs js qs es old new reg prior revised f xs :=
  at105 _ _ _ _ _ _ _ _ _ _ _ id cj cq ce f xs

end Succession
end IdentityCheck
end Posting
end History
end Obligations.Audit.FiniteConsistency
