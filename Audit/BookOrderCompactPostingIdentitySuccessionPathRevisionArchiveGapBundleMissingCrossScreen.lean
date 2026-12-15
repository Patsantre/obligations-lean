import Audit.BookOrderCompactPostingIdentitySuccessionPathRevisionArchiveGapBundleMissingCrossCertificate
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
namespace Cross
variable (files : J → Dossier P B)
  {R : Type} (watch : Q → FiniteConsistency.Entry J) (eqs : R → Equation J)
variable [DecidableEq J] (js : List J) (qs : List Q) (es : List R)
variable (old new : Snapshot P) (kind : DebtId → ClaimTransfer.Character) (known : List (Row P)) (guesses : List (List (Row P)))
variable (prior revised : List (Demand P))

local notation "solves" => Bundle.solution files watch eqs js qs es old new kind
local notation "pool" => viable files watch eqs js qs es old new kind known guesses prior revised
local notation "fitsCase" => explainsCase files watch eqs js qs es old new kind known guesses prior revised
local notation "least" => minimalCase files watch eqs js qs es old new kind known guesses prior revised

def screen (m : Mask) :=
  let add := supplement guesses m
  (scanWithin prior old.input.seen add && scanWithin revised new.input.seen add) &&
    (both prior revised old new kind known).all fun pair =>
      add.any (Missing.candidate old new kind (momentOf new old pair.1) pair.2)
where
  scanWithin (claims : List (Demand P)) (t : Moment) (add : List (Row P)) :=
    (Missing.scan old new kind known t claims).all fun g =>
      add.any (Missing.candidate old new kind t g)

theorem survives (m : Mask) (ok : fitsCase m) :
    screen old new kind known guesses prior revised m = true := by
  obtain ⟨_,ds,f,xs,h⟩ := ok
  have withinOne (t : Moment) (g : GapAt P) (u : flagged old new kind known prior revised t g) :
      (supplement guesses m).any (Missing.candidate old new kind t g) = true := by
    obtain ⟨row,r,a,_⟩ := Missing.scan105 _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ h u
    exact List.any_eq_true.mpr ⟨row,r,a⟩
  simp only [screen,screen.scanWithin,Bool.and_eq_true,List.all_eq_true]
  refine ⟨⟨fun g u => withinOne _ g (.inl ⟨rfl,u⟩),fun g u => withinOne _ g (.inr ⟨rfl,u⟩)⟩,?_⟩
  rintro ⟨flag,g⟩ u
  obtain ⟨row,r,a,_⟩ := scan105 files watch eqs js qs es old new kind known _ prior revised
    flag g ds f xs h u
  exact List.any_eq_true.mpr ⟨row,r,a⟩

theorem sameFilter (xs : List Mask) (fast slow : Mask → Bool)
    (h : ∀ m ∈ xs, slow m = true → fast m = true) :
    xs.filter (fun m => fast m && slow m) = xs.filter slow := by
  induction xs with
  | nil => rfl
  | cons m ms ih =>
    rw [List.filter_cons,List.filter_cons,ih (fun x u => h x (.tail _ u))]
    cases e : slow m with
    | false => simp
    | true => simp [h _ (.head _) e]

variable [DecidableEq (Source files)]
def screened :=
  let eligible := screen old new kind known guesses prior revised
  (masks guesses.length).filter fun m => eligible m &&
    (audit files watch eqs js qs es old new kind known guesses prior revised m).any
      fun p => successful p.2

theorem screened105 (cj : ∀ j, j ∈ js) (cq : ∀ q, q ∈ qs) (ce : ∀ i, i ∈ es) :
    screened files watch eqs js qs es old new kind known guesses prior revised = pool := by
  unfold screened viable
  apply sameFilter
  intro m u h
  apply survives files watch eqs js qs es
  exact (viable105 _ _ _ _ _ _ _ _ _ _ _ _ _ cj cq ce m).mp (List.mem_filter.mpr ⟨u,h⟩)

def review : Option Report :=
  if incomplete new known guesses then none else
    some (summarize guesses.length (screened files watch eqs js qs es old new kind known guesses prior revised))

theorem review105 (cj : ∀ j, j ∈ js) (cq : ∀ q, q ∈ qs) (ce : ∀ i, i ∈ es) :
    review files watch eqs js qs es old new kind known guesses prior revised =
    assess files watch eqs js qs es old new kind known guesses prior revised := by
  rw [review,screened105 _ _ _ _ _ _ _ _ _ _ _ _ _ cj cq ce]
  rfl

end Cross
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
