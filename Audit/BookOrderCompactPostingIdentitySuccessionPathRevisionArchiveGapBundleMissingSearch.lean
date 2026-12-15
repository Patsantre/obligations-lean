import Audit.BookOrderCompactPostingIdentitySuccessionPathRevisionArchiveGapBundleMissingMinimal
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
namespace Gap
namespace Bundle
namespace Missing

def supplement : List (List (Row P)) → Mask → List (Row P)
  | block :: blocks, b :: bs =>
    if b then block ++ supplement blocks bs else supplement blocks bs
  | _, _ => []

theorem retained (blocks : List (List (Row P))) (m : Mask) (row : Row P) :
    row ∈ supplement blocks m ↔
      ∃ i block, blocks.get? i = some block ∧ uses m i ∧ row ∈ block := by
  induction blocks generalizing m with
  | nil => simp [supplement,List.get?]
  | cons x xs ih =>
    cases m with
    | nil => simp [supplement,uses,List.get?]
    | cons b bs =>
      have e : row ∈ supplement (x::xs) (b::bs) ↔
          (b = true ∧ row ∈ x) ∨ row ∈ supplement xs bs := by
        cases b <;> simp [supplement,inUnion]
      rw [e,ih]
      constructor
      · rintro (⟨k,u⟩|⟨i,block,h,k,u⟩)
        · exact ⟨0,x,rfl,by simp [uses,k],u⟩
        exact ⟨i+1,block,h,k,u⟩
      rintro ⟨i,block,h,k,u⟩
      cases i with
      | zero =>
        change some x = some block at h
        cases h
        exact .inl ⟨by simpa [uses] using k,u⟩
      | succ i => exact .inr ⟨i,block,h,k,u⟩

variable (files : J → Dossier P B)
  {R : Type} (watch : Q → FiniteConsistency.Entry J) (eqs : R → Equation J)
variable [DecidableEq J] (js : List J) (qs : List Q) (es : List R)
variable (old new : Snapshot P) (kind : DebtId → ClaimTransfer.Character) (known : List (Row P)) (guesses : List (List (Row P)))
variable (prior revised : List (Demand P))

local notation "solves" => Bundle.solution files watch eqs js qs es old new kind

def explainsCase (m : Mask) :=
  m.length = guesses.length ∧
  ∃ batch f xs, solves (known ++ supplement guesses m) prior revised batch f xs

def minimalCase (m : Mask) :=
  explainsCase files watch eqs js qs es old new kind known guesses prior revised m ∧
  ∀ b, explainsCase files watch eqs js qs es old new kind known guesses prior revised b →
    subset b m → b = m

variable [DecidableEq (Source files)]
def audit (m : Mask) :=
  Bundle.attempts files watch eqs js qs es old new kind
    (known ++ supplement guesses m) prior revised

def viable :=
  (masks guesses.length).filter fun m =>
    (audit files watch eqs js qs es old new kind known guesses prior revised m).any
      fun p => successful p.2

local notation "pool" => viable files watch eqs js qs es old new kind known guesses prior revised
local notation "fitsCase" => explainsCase files watch eqs js qs es old new kind known guesses prior revised

theorem viable105 (cj : ∀ j, j ∈ js) (cq : ∀ q, q ∈ qs) (ce : ∀ i, i ∈ es)
    (m : Mask) : m ∈ pool ↔ fitsCase m := by
  rw [viable,List.mem_filter,masks_exact,List.any_eq_true,explainsCase]
  apply and_congr_right
  intro _
  constructor
  · rintro ⟨⟨ds,out⟩,k,p⟩
    obtain ⟨f,xs,fs,w,u⟩ := (success_exact ..).mp p
    change out = _ at w
    subst out
    exact ⟨ds,f,xs,(Bundle.search105 _ _ _ _ _ _ _ _ _ _ _ _ cj cq ce ds f xs).mp ⟨fs,k,u⟩⟩
  rintro ⟨ds,f,xs,h⟩
  obtain ⟨fs,v,w⟩ := (Bundle.search105 _ _ _ _ _ _ _ _ _ _ _ _ cj cq ce ds f xs).mpr h
  exact ⟨_,v,(success_exact ..).mpr ⟨f,xs,fs,rfl,w⟩⟩

theorem minimal105 (cj : ∀ j, j ∈ js) (cq : ∀ q, q ∈ qs) (ce : ∀ i, i ∈ es)
    (m : Mask) : m ∈ reduce pool ↔
      minimalCase files watch eqs js qs es old new kind known guesses prior revised m := by
  simp only [reduce_exact,minimal,minimalCase,viable105 _ _ _ _ _ _ _ _ _ _ _ _ _ cj cq ce]

theorem necessary105 (cj : ∀ j, j ∈ js) (cq : ∀ q, q ∈ qs) (ce : ∀ i, i ∈ es)
    (i : Nat) : necessary pool i = true ↔ (∃ m, fitsCase m) ∧ ∀ m, fitsCase m → uses m i := by
  simp only [necessary_exact,viable105 _ _ _ _ _ _ _ _ _ _ _ _ _ cj cq ce]

end Missing
end Bundle
end Gap
end Archive
end Revision
end Path
end Succession
end IdentityCheck
end Posting
end History
end Obligations.Audit.FiniteConsistency
