import Audit.BalanceSelection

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

def verify (r : Rows J K) :=
  (keys.all fun k => ids.any fun j => decide (r j k = some (table xs n addr k))) &&
  ids.all fun j => keys.all fun k =>
    match r j k with
    | none => true
    | some v => !(dates j).before (addr k).date && decide (table xs n addr k = v)

theorem verify_iff (r : Rows J K) :
    verify xs n dates addr ids keys r = true ↔ supported xs n dates addr r := by
  simp only [verify,Bool.and_eq_true,List.all_eq_true,List.any_eq_true,decide_eq_true_eq]
  constructor
  · rintro ⟨src,time⟩
    constructor
    · intro k
      obtain ⟨j,_,h⟩ := src k (fields k)
      exact ⟨j,h⟩
    intro j k v h
    simpa [h] using time j (cover j) k (fields k)
  rintro ⟨src,time⟩
  constructor
  · intro k _
    obtain ⟨j,h⟩ := src k
    exact ⟨j,cover j,h⟩
  intro j _ k _
  cases h : r j k with
  | none => rfl
  | some v => simp [(time j k v h).1,(time j k v h).2]

def options (j : J) :=
  lines (RegistryArchive.dated uses dates j) (projection xs a) (seed j)

def find :=
  scan (options xs uses dates a seed)
    (fun r => if verify xs n dates addr ids keys r then some r else none)
    ids (fun _ _ => none)

def accepted (r : Rows J K) :=
  (∀ j, r j ∈ options xs uses dates a seed j) ∧ supported xs n dates addr r

theorem selected (r : Rows J K) (h : find xs n uses dates addr a ids keys seed = some r) :
    accepted xs n uses dates addr a seed r := by
  obtain ⟨q,m,_,test⟩ := scan_ok _ _ _ _ _ h
  split at test <;> try contradiction
  rename_i pass
  cases test
  exact ⟨fun j => m j (cover j),(verify_iff _ _ _ _ _ _ cover fields _).mp pass⟩

theorem exists_iff :
    (find xs n uses dates addr a ids keys seed).isSome = true ↔
      ∃ r, accepted xs n uses dates addr a seed r := by
  constructor
  · cases h : find xs n uses dates addr a ids keys seed with
    | none => intro h; contradiction
    | some r => exact fun _ => ⟨r,selected _ _ _ _ _ _ _ _ _ cover fields _ h⟩
  rintro ⟨r,m,pass⟩
  apply (scan_iff _ _ _ _).mpr
  refine ⟨r,fun j _ => m j,fun j no => False.elim (no (cover j)),?_⟩
  simp [(verify_iff _ _ _ _ _ _ cover fields _).mpr pass]

def check := BalanceHistory.check old xs rs n a claims &&
  (find xs n uses dates addr a ids keys seed).isSome

end Obligations.Audit.BalanceSelection
