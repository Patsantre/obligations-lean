import Audit.BookOrderCompactPostingIdentitySuccessionPathRevisionAutomatic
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
variable (files : J → Dossier P B)
  {R : Type} (watch : Q → Entry J) (eqs : R → Equation J)
variable [DecidableEq J] (js : List J) (qs : List Q) (es : List R)
variable (old new : Snapshot P) (reg : Register P) (plan : Plan)
variable (prior revised : List (Demand P))
local notation "leftReg" => normalize reg
local notation "rightReg" => normalize (update reg plan)
local notation "left" => includeAreas leftReg old prior
local notation "right" => includeAreas rightReg new revised

def attainable (f : Source files → String) :=
  ∃ changes xs, coherent files watch eqs js qs es old new reg changes prior revised f xs

variable [DecidableEq (Source files)]
local notation "runAll" => automatic files watch eqs js qs es old new reg prior revised
local notation "valid" => attainable files watch eqs js qs es old new reg prior revised

def verdict : Except Issue (Verdict (Source files)) :=
  (runAll).map fun result => match result with
    | none => .none
    | some (_,fs) => decideLinks (sources files js) fs

theorem member105 (cj : ∀ j, j ∈ js) (cq : ∀ q, q ∈ qs) (ce : ∀ i, i ∈ es)
    (f : Source files → String) :
    valid f ↔ ∃ xs fs, runAll = .ok (some (xs,fs)) ∧ f ∈ fs := by
  constructor
  · rintro ⟨changes,xs,h⟩
    exact ⟨xs,(automatic105 _ _ _ _ _ _ _ _ _ _ _ cj cq ce f xs).mpr ⟨changes,h⟩⟩
  rintro ⟨xs,h⟩
  obtain ⟨changes,u⟩ := (automatic105 _ _ _ _ _ _ _ _ _ _ _ cj cq ce f xs).mp h
  exact ⟨changes,xs,u⟩

theorem verdict105 (cj : ∀ j, j ∈ js) (cq : ∀ q, q ∈ qs) (ce : ∀ i, i ∈ es)
    (out : Verdict (Source files))
    (h : verdict files watch eqs js qs es old new reg prior revised = .ok out) :
    describes valid out := by
  have eq := member105 files watch eqs js qs es old new reg prior revised cj cq ce
  cases e : runAll with
  | error => simp [verdict,e,Except.map] at h
  | ok o =>
    cases o with
    | none =>
      simp [verdict,e,Except.map] at h
      subst out
      intro f m
      obtain ⟨_,_,u,_⟩ := (eq f).mp m
      rw [e] at u
      cases u
    | some pair =>
      rcases pair with ⟨xs,fs⟩
      simp [verdict,e,Except.map] at h
      subst out
      have ext : valid = (fun f => f ∈ fs) := by
        funext f
        apply propext
        rw [eq]
        simp [e,and_assoc]
      rw [ext]
      exact verdict_exact _ (sources_all files js cj) fs

theorem reportUnique (cj : ∀ j, j ∈ js) (cq : ∀ q, q ∈ qs) (ce : ∀ i, i ∈ es)
    (other : Plan) (f g : Source files → String) (xs ys : List Adjustment)
    (a : coherent files watch eqs js qs es old new reg plan prior revised f xs)
    (b : coherent files watch eqs js qs es old new reg other prior revised g ys) : xs = ys := by
  obtain ⟨_,h,_⟩ := (automatic105 _ _ _ _ _ _ _ _ _ _ _ cj cq ce f xs).mpr ⟨plan,a⟩
  obtain ⟨_,k,_⟩ := (automatic105 _ _ _ _ _ _ _ _ _ _ _ cj cq ce g ys).mpr ⟨other,b⟩
  exact congrArg Prod.fst (Option.some.inj (Except.ok.inj (h.symm.trans k)))

end Revision
end Path
end Succession
end IdentityCheck
end Posting
end History
end Obligations.Audit.FiniteConsistency
