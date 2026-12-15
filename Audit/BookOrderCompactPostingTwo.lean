import Audit.BookOrderCompactPostingSnapshot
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
variable (files : J → Dossier P B) (identify : Source files → String)
  {R : Type} (watch : Q → Entry J) (eqs : R → Equation J)
variable [DecidableEq J] (js : List J) (qs : List Q) (es : List R)

local notation "rs" => returns files identify js
local notation "points" => point files identify
variable (old new : Snapshot P)

def compatible (z : Snapshot P) (vs : J → List (Voucher P)) :=
  ∃ a, pinned rs watch points vs a ∧ explainsSnapshot z a

theorem compatible_exact (z : Snapshot P) (vs : J → List (Voucher P)) :
    compatible files identify watch js z vs ↔
      ∃ ss, compileSnapshot z = .ok (true,ss) ∧ fixed files identify watch js vs ss := by
  constructor
  · rintro ⟨a,p,h⟩
    obtain ⟨ss,e,k⟩ := (snapshot_exact z a).mpr h
    exact ⟨ss,e,a,p,k⟩
  rintro ⟨ss,e,a,p,k⟩
  exact ⟨a,p,(snapshot_exact z a).mp ⟨ss,e,k⟩⟩

def two (x y : List Stamp) (b : Bool) := if b then y else x

def together (x y : List Stamp) :=
  batch files identify watch eqs js qs es (two x y) [false,true]

theorem together_exact (cj : ∀ j, j ∈ js) (cq : ∀ q, q ∈ qs) (ce : ∀ i, i ∈ es)
    (x y : List Stamp) :
    together files identify watch eqs js qs es x y = true ↔
      sound rs ∧ ∃ vs : J → List (Voucher P), (∀ j, realizations (files j) (vs j)) ∧
        (∀ i, check (eqs i) (fun j => answer (vs j)) = true) ∧
        fixed files identify watch js vs x ∧ fixed files identify watch js vs y := by
  rw [together,batch105 _ _ _ _ _ _ _ _ _ cj cq ce (by intro b; cases b <;> simp) false]
  have both (p : Bool → Prop) : (∀ b, p b) ↔ p false ∧ p true :=
    ⟨fun h => ⟨h false,h true⟩,fun h b => by cases b; exact h.1; exact h.2⟩
  simp [both,two]

end Posting
end History
end Obligations.Audit.FiniteConsistency
