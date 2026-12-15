import Audit.BalanceSelectionJoint

namespace Obligations.Audit.BalanceSelection
open Consistency Composition BalanceLinks RegistryBranches RegistryExtension
open RegistrySearch ParagraphFields LocalVariants
open BalanceHistory (File)
open SettlementPaths (Date)
open Surety (Moment)
variable {I J K : Type} [DecidableEq I]
  (old : List SettlementSeries.Receipt) (xs : File I)
  (rs : I → SettlementReview.Record) (n : I → Option Nat)
  (uses : J → App I K) (dates : J → Moment)
  (addr : K → Address I) (a : Date)
variable [DecidableEq J]
  [∀ j, Decidable ((RegistryArchive.dated uses dates j).applies (projection xs a))]
  (claims : List I) (ids : List J) (keys : List K)
  (seed : ∀ j, Evidence (RegistryArchive.dated uses dates j) (projection xs a))
  (roster : ∀ i, i ∈ claims) (cover : ∀ j, j ∈ ids) (fields : ∀ k, k ∈ keys)

variable (owner : K → J)

/-- В других строках поле должно отсутствовать даже при альтернативном исходе. -/
def exclusive := ∀ j, ∀ row ∈ options xs uses dates a seed j,
  ∀ k, j ≠ owner k → row k = none

def required (j : J) (row : Report K (fun _ => Option Nat)) :=
  ∀ k, owner k = j →
    (dates j).before (addr k).date = false ∧ row k = some (table xs n addr k)

theorem independent (unique : exclusive xs uses dates a seed owner) :
    (∃ r, accepted xs n uses dates addr a seed r) ↔
      ∀ j, ∃ row ∈ options xs uses dates a seed j, required xs n dates addr owner j row := by
  constructor
  · rintro ⟨r,m,src,time⟩ j
    refine ⟨r j,m j,?_⟩
    intro k h
    obtain ⟨i,hit⟩ := src k
    have eq : i = owner k := by
      apply Classical.byContradiction
      intro ne
      rw [unique i _ (m i) k ne] at hit
      contradiction
    rw [h] at eq
    subst i
    exact ⟨(time j k _ hit).1,hit⟩
  intro each
  obtain ⟨r,all⟩ := Classical.axiomOfChoice each
  refine ⟨r,fun j => (all j).1,fun k => ⟨owner k,((all _).2 k rfl).2⟩,?_⟩
  intro j k v hit
  by_cases eq : owner k = j
  · obtain ⟨time,val⟩ := (all j).2 k eq
    exact ⟨time,Option.some.inj (val.symm.trans hit)⟩
  rw [unique j _ (all j).1 k (Ne.symm eq)] at hit
  contradiction

def ownerCheck :=
  ids.all fun j => (options xs uses dates a seed j).any fun row =>
    keys.all fun k => if owner k = j then
      !(dates j).before (addr k).date && decide (row k = some (table xs n addr k))
      else true

theorem owner_iff (unique : exclusive xs uses dates a seed owner) :
    ownerCheck xs n uses dates addr a ids keys seed owner = true ↔
      (find xs n uses dates addr a ids keys seed).isSome = true := by
  rw [exists_iff _ _ _ _ _ _ _ _ _ cover fields,
    independent _ _ _ _ _ _ _ _ unique]
  simp only [ownerCheck,List.all_eq_true,List.any_eq_true]
  constructor
  · intro test j
    obtain ⟨row,m,h⟩ := test j (cover j)
    exact ⟨row,m,fun k eq => by simpa [eq] using h k (fields k)⟩
  intro ok j _
  obtain ⟨row,m,h⟩ := ok j
  refine ⟨row,m,?_⟩
  intro k _
  split
  · rename_i eq
    simp [(h k eq).1,(h k eq).2]
  rfl

def verifyOwner :=
  ids.all fun j => (options xs uses dates a seed j).all fun row =>
    keys.all fun k => decide (j = owner k) || (row k).isNone

theorem verifyOwner_iff :
    verifyOwner xs uses dates a ids keys seed owner = true ↔
      exclusive xs uses dates a seed owner := by
  simp only [verifyOwner,List.all_eq_true,Bool.or_eq_true,decide_eq_true_eq]
  constructor
  · intro test j row m k ne
    exact Option.eq_none_of_isNone ((test j (cover j) row m k (fields k)).resolve_left ne)
  intro ok j _ row m k _
  by_cases eq : j = owner k
  · exact Or.inl eq
  exact Or.inr (by rw [ok j row m k eq]; rfl)

def fast := BalanceHistory.check old xs rs n a claims &&
  (if verifyOwner xs uses dates a ids keys seed owner then
    ownerCheck xs n uses dates addr a ids keys seed owner
   else (find xs n uses dates addr a ids keys seed).isSome)

theorem fast_iff (ready : RegistryArchive.Ready uses dates (projection xs a)) :
    fast old xs rs n uses dates addr a claims ids keys seed owner = true ↔
      (BalanceLinks.model old xs rs n uses dates addr).admissible a ∧
      ∃ out, Witness (BalanceLinks.model old xs rs n uses dates addr) a out := by
  rw [← check_iff _ _ _ _ _ _ _ _ _ _ _ _ roster cover fields ready,
    fast,check,Bool.and_eq_true,Bool.and_eq_true]
  split
  · rename_i hit
    rw [owner_iff xs n uses dates addr a ids keys seed cover fields owner
      ((verifyOwner_iff _ _ _ _ _ _ _ cover fields owner).mp hit)]
  rfl

end Obligations.Audit.BalanceSelection
