import Audit.BookOrderCompactPostingIdentitySuccessionPathUnordered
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

variable (lo hi seen : Moment) (f : File P)
def during (d : Deed P) := lo.before (date d) && active hi d
def interval := (sort f.deeds).filter (during lo hi)

theorem splitDates (le : hi.before lo = false) (ds : List (Deed P)) (h : ordered ds) :
    ds.filter (active hi) = ds.filter (active lo) ++ ds.filter (during lo hi) := by
  induction ds with
  | nil => rfl
  | cons d ds ih =>
    rw [List.filter_cons,List.filter_cons,List.filter_cons]
    cases k : lo.before (date d) with
    | false =>
      have u := transTime k le
      simp [active,during,k,u,ih h.2]
    | true =>
      have z : ds.filter (active lo) = [] := by
        apply noneActive
        intro x m
        have v := h.1 x m
        simp [active,Surety.Moment.before] at *
        omega
      have q := ih h.2
      rw [z,List.nil_append] at q
      simp [active,during,k,z,q]

theorem divide (c : Card P) (ch : ClaimTransfer.Character) (a b : Layout P)
    (xs ys : List (Deed P)) :
    Valid c seen ch a (xs ++ ys) b ↔
      ∃ m, Valid c seen ch a xs m ∧ Valid c seen ch m ys b := by
  induction xs generalizing a with
  | nil =>
    constructor
    · exact fun h => ⟨a,.done _,h⟩
    rintro ⟨m,e,k⟩
    cases e
    exact k
  | cons d ds ih =>
    constructor
    · intro h
      cases h with
      | step p s r =>
        obtain ⟨m,u,v⟩ := (ih _).mp r
        exact ⟨m,.step p s u,v⟩
    rintro ⟨m,h,v⟩
    cases h with
    | step p s u => exact .step p s ((ih _).mpr ⟨m,u,v⟩)

theorem extendHistory (le : hi.before lo = false) (a b : Layout P)
    (start : possible lo seen f a) :
    possible hi seen f b ↔
      (∀ d ∈ f.deeds, stable hi seen d) ∧ Valid f.source seen f.character a (interval lo hi f) b := by
  have pre := (run_exact ..).mp ((recover ..).mpr start)
  rw [← recover,run_exact,explains]
  change ((∀ d ∈ sort f.deeds, stable hi seen d) ∧
    Valid f.source seen f.character (initial f.source) ((sort f.deeds).filter (active hi)) b) ↔ _
  simp only [mem_sort,splitDates lo hi le _ (ordered_sort f.deeds),divide]
  constructor
  · rintro ⟨k,m,u,v⟩
    have e : a = m := deterministic _ _ _ _ _ _ _ pre.2 u
    exact ⟨k,e.symm ▸ v⟩
  exact fun h => ⟨h.1,a,pre.2,h.2⟩

theorem requiresDeed (le : hi.before lo = false) (a b : Layout P)
    (start : possible lo seen f a) (finish : possible hi seen f b)
    (i : Nat) (changeAt : b i ≠ a i) :
    ∃ d ∈ f.deeds, lo.before (date d) = true ∧ hi.before (date d) = false ∧ inside (scope d) i := by
  have v := ((extendHistory lo hi seen f le a b start).mp finish).2
  apply Classical.byContradiction
  intro neg
  apply changeAt
  apply untouched _ _ _ _ _ _ v
  intro d m insideD
  simp [interval,List.mem_filter,during,active,mem_sort] at m
  exact neg ⟨d,m.1,m.2.1,m.2.2,insideD⟩

theorem differentParties (reg : Register P) (z w : Snapshot P) (r t : Setoff.Result P)
    (q p : Demand P) (file : reg (address q) = some (.sequence f))
    (key : address p = address q) (e : w.input.seen = z.input.seen)
    (le : p.span.cut.before q.span.cut = false)
    (first : supports (normalize reg) z r q) (last : supports (normalize reg) w t p)
    (i : Nat) (u : within q i) (v : within p i) (diff : p.roles ≠ q.roles) :
    ∃ d ∈ f.deeds, q.span.cut.before (date d) = true ∧ p.span.cut.before (date d) = false ∧
      inside (scope d) i := by
  obtain ⟨_,_,_,_,_,_,⟨a,h,k⟩,_⟩ := (normalized_exact _ _ _ _ _ file).mp first
  obtain ⟨_,_,_,_,_,_,⟨b,g,l⟩,_⟩ := (normalized_exact reg w t p f (key.symm ▸ file)).mp last
  rw [e] at g
  apply requiresDeed _ _ _ _ le a b h g i
  intro eq
  have x : (a i).current = q.roles := Option.some.inj (k i u)
  have y : (b i).current = p.roles := Option.some.inj (l i v)
  rw [eq,x] at y
  exact diff y.symm

end Path
end Succession
end IdentityCheck
end Posting
end History
end Obligations.Audit.FiniteConsistency
