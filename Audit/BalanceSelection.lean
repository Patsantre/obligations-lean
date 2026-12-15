import Audit.BalanceLinks
import Audit.RegistryConservative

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

abbrev Rows (J K : Type) := J → Report K (fun _ => Option Nat)

def supported (r : Rows J K) :=
  (∀ k, ∃ j, r j k = some (table xs n addr k)) ∧
  ∀ j k v, r j k = some v → (dates j).before (addr k).date = false ∧ table xs n addr k = v

def rows (out : LocalResult uses dates) : Rows J K :=
  record (RegistryArchive.dated uses dates) out

theorem origin (right : LocalResult uses dates)
    (w : Witness (RegistryArchive.model old uses dates) (projection xs a) right)
    (j : J) (k : K) (v : Option Nat) (hit : rows uses dates right j k = some v) :
    ∃ x, (RegistryArchive.dated uses dates j).applies (projection xs a) ∧
      right.2 j = some x ∧ (uses j).encode x k = some v := by
  by_cases on : (RegistryArchive.dated uses dates j).applies (projection xs a)
  · obtain ⟨x,h,_⟩ := (w.1 j).1 on
    exact ⟨x,on,h,by simpa [rows,record,h,RegistryArchive.dated] using hit⟩
  simp [rows,record,(w.1 j).2 on] at hit

theorem agreement (left : BalanceHistory.Results xs rs n)
    (l : Witness (BalanceHistory.model old xs rs n) a left)
    (right : LocalResult uses dates)
    (w : Witness (RegistryArchive.model old uses dates) (projection xs a) right) :
    agree xs rs n uses dates addr a left right ↔
      supported xs n dates addr (rows uses dates right) := by
  have fit (j) := recorded (RegistryArchive.dated uses dates)
    (fun b => RegistryArchive.Clean old b ∧ RegistryArchive.Ready uses dates b)
    (projection xs a) right w j
  have det (k : K) (h : a.cut.before (addr k).date = false) :
      (left (addr k).claim (addr k).date).1 (addr k).field = table xs n addr k :=
    congrFun (BalanceHistory.determined old xs rs n a left l _ _ h) _
  constructor
  · rintro ⟨⟨src,time⟩,eq⟩
    have same (k) : right.1 k = table xs n addr k := by
      obtain ⟨j,x,on,hit,h⟩ := src k
      exact (eq k).trans (det k (DatedObservations.le_trans (time j x hit k _ h) on.1))
    constructor
    · intro k
      obtain ⟨j,x,_,hit,h⟩ := src k
      exact ⟨j,by rw [← same]; simpa [rows,record,hit,RegistryArchive.dated] using h⟩
    intro j k v h
    obtain ⟨x,_,hit,m⟩ := origin old xs uses dates a right w j k v h
    exact ⟨time j x hit k v m,(same k).symm.trans (fit j k v h)⟩
  rintro ⟨src,time⟩
  have certified (k) : right.1 k = table xs n addr k ∧
      a.cut.before (addr k).date = false := by
    obtain ⟨j,h⟩ := src k
    obtain ⟨_,on,_⟩ := origin old xs uses dates a right w j k _ h
    exact ⟨fit j k _ h,DatedObservations.le_trans (time j k _ h).1 on.1⟩
  refine ⟨⟨?_,?_⟩,fun k => (certified k).1.trans (det k (certified k).2).symm⟩
  · intro k
    obtain ⟨j,h⟩ := src k
    rw [(certified k).1]
    exact ⟨j,origin old xs uses dates a right w j k _ h⟩
  intro j x hit k v h
  exact (time j k v (by simpa [rows,record,hit,RegistryArchive.dated] using h)).1

end Obligations.Audit.BalanceSelection
