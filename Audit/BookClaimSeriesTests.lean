import Audit.BookClaimPriority
namespace Obligations.Audit.BookClaimSeriesTests
open BookClaimPriority BookClaimPortions BookClaimDivision BookImpute PaymentAllocation
open BookSameData (bill)
open BookEditionsTests (points)
open BookPointLinks (sample)
set_option maxHeartbeats 3500000
set_option maxRecDepth 8192

def ordinaryPair := binary 11 12 true false
def designated : Pair := {ordinaryPair with notice := .sent .oral .first (some true) .during}
def equal := binary 11 11 true true
def different : Order := (PairTiming.dated 11 12).defaultOrder .securedOtherwise .unsecured 11
def trial (rs : List Row) : Case := ⟨BookClaimCases.sale,⟨16,0⟩,rs⟩
def one (p : Pair) := trial [⟨sample 1 290 11 11,p⟩]
def two (n m : Nat) (p q : Pair) :=
  trial [⟨sample 1 n 11 11,p⟩,⟨sample 2 m 12 12,q⟩]

theorem readings : choose ordinaryPair ≠ .ok different ∧
    different = .firstThen .first ∧
    solve (one ordinaryPair) = some (.ok [⟨⟨190,100⟩,0⟩]) ∧
    solve (one {ordinaryPair with special := .agreement different}) =
      some (.ok [⟨⟨290,0⟩,0⟩]) :=
  ⟨(divergence 11 12 11 true false).mpr (.inl ⟨by decide,by decide,rfl,rfl⟩),rfl,rfl,rfl⟩

theorem examples :
    solve (two 39 351 equal equal) = some (.ok [⟨⟨29,10⟩,0⟩,⟨⟨261,90⟩,0⟩]) ∧
    solve (two 39 1 equal equal) = some (.error ⟨1,.amount .fractionalUnit⟩) ∧
    solve (one {ordinaryPair with notice := .sent .written .first none .prompt}) =
      some (.error ⟨0,.priority .receipt⟩) ∧
    solve (two 250 110 designated designated) = some (.ok [⟨⟨250,0⟩,0⟩,⟨⟨40,0⟩,70⟩]) :=
  ⟨rfl,rfl,rfl,rfl⟩

theorem contrast105 : gives (one ordinaryPair) false ∧ ¬ gives (one ordinaryPair) true ∧
    gives (one designated) true ∧ ¬ gives (one designated) false := by
  have ok : accepted (one ordinaryPair) := (prepared_iff ..).mp rfl
  have ok' : accepted (one designated) := (prepared_iff ..).mp rfl
  have h : ∀ r ∈ (one ordinaryPair).rows, unmarked r.facts := by
    intro r m
    obtain rfl : r = ⟨sample 1 290 11 11,ordinaryPair⟩ :=
      (List.mem_cons.mp m).resolve_right (by simp)
    exact ⟨rfl,rfl,rfl,rfl⟩
  have notice : priority (one designated).rows (.only .first) := by
    intro r m
    obtain rfl : r = ⟨sample 1 290 11 11,designated⟩ :=
      (List.mem_cons.mp m).resolve_right (by simp)
    exact BookImpute.priority ordinaryPair .first .oral .during (.inr (.inl rfl))
  rw [default105 _ _ ok h,default105 _ _ ok h,directed105 _ _ ok' notice,directed105 _ _ ok' notice]
  decide

theorem witness105 :
    (∃ core, BookClaimSeries.uniform bill [] points core) ∧
    (gives (one ordinaryPair) false ∧ ¬ gives (one ordinaryPair) true ∧
      gives (one designated) true ∧ ¬ gives (one designated) false) ∧
    BookClaimSeries.joint bill [] points (two 39 351 equal equal)
      [⟨⟨29,10⟩,0⟩,⟨⟨261,90⟩,0⟩] true := by
  refine ⟨(BookClaimSeries.uniform105 ..).mpr BookAcrossPayments.bg,contrast105,
    (BookClaimSeries.joint105 ..).mpr ⟨BookAcrossPayments.bg,examples.1,?_⟩⟩
  exact ⟨fun _ => rfl,fun _ => rfl⟩

end Obligations.Audit.BookClaimSeriesTests
