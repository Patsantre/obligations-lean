import Audit.BalanceSelectionSearch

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

variable (clean : RegistryArchive.Clean old (projection xs a))
  (ready : RegistryArchive.Ready uses dates (projection xs a))

def recover (r : Rows J K) : LocalResult uses dates :=
  RegistryWitness.output (RegistryArchive.dated uses dates)
    (prior (RegistryArchive.dated uses dates) (projection xs a) seed ids keys r)
    (table xs n addr)

theorem realize (left : BalanceHistory.Results xs rs n)
    (l : Witness (BalanceHistory.model old xs rs n) a left)
    (r : Rows J K) (ok : accepted xs n uses dates addr a seed r) :
    let right := recover xs n uses dates addr a ids keys seed r
    rows uses dates right = r ∧
      Witness (BalanceLinks.model old xs rs n uses dates addr) a (left,right) := by
  have fit (j) : extendsReport (table xs n addr) (r j) :=
    fun k v h => (ok.2.2 j k v h).2
  have pass := (compatible_iff ids keys cover fields (table xs n addr) r).mpr ⟨_,fit⟩
  obtain ⟨verified,eq⟩ := prior_ok (RegistryArchive.dated uses dates) (projection xs a)
    seed ids keys cover fields (RegistryArchive.valid _ _ _ _ clean ready)
    (table xs n addr) r ok.1 pass
  let right := recover xs n uses dates addr a ids keys seed r
  have same : rows uses dates right = r := funext eq
  have w : Witness (RegistryArchive.model old uses dates) (projection xs a) right :=
    verified.1 _ (fun b => RegistryArchive.Clean old b ∧ RegistryArchive.Ready uses dates b)
  refine ⟨same,(Composition.witness_iff ..).mpr ⟨l,w,?_⟩⟩
  apply (agreement old xs rs n uses dates addr a left l right w).mpr
  rw [same]
  exact ok.2

theorem extract (left : BalanceHistory.Results xs rs n) (right : LocalResult uses dates)
    (w : Witness (BalanceLinks.model old xs rs n uses dates addr) a (left,right)) :
    accepted xs n uses dates addr a seed (rows uses dates right) := by
  obtain ⟨l,h,link⟩ := (Composition.witness_iff ..).mp w
  refine ⟨?_,(agreement old xs rs n uses dates addr a left l right h).mp link⟩
  intro j
  apply (member _ _ (seed j) (RegistryArchive.valid _ _ _ _ clean ready j) _).mpr
  constructor
  · intro on
    obtain ⟨x,hit,localOk,_⟩ := RegistryModel.projection (RegistryArchive.dated uses dates)
      (fun b => RegistryArchive.Clean old b ∧ RegistryArchive.Ready uses dates b)
      (projection xs a) right h j on
    exact ⟨x,localOk,by simp [rows,record,hit]⟩
  intro off
  have cleared : right.2 j = none := (h.1 j).2 off
  simp [rows,record,cleared]

theorem check_iff :
    check old xs rs n uses dates addr a claims ids keys seed = true ↔
      (BalanceLinks.model old xs rs n uses dates addr).admissible a ∧
      ∃ out, Witness (BalanceLinks.model old xs rs n uses dates addr) a out := by
  rw [check,Bool.and_eq_true,BalanceHistory.check_iff _ _ _ _ _ _ roster,
    exists_iff _ _ _ _ _ _ _ _ _ cover fields]
  constructor
  · rintro ⟨⟨ok,left,l⟩,r,pass⟩
    have archive : RegistryArchive.Clean old (projection xs a) := ⟨ok.1,ok.2.1⟩
    refine ⟨⟨ok,archive,ready⟩,⟨left,recover xs n uses dates addr a ids keys seed r⟩,?_⟩
    exact (realize old xs rs n uses dates addr a ids keys seed cover fields archive ready left l r pass).2
  rintro ⟨⟨ok,archive,_⟩,⟨left,right⟩,w⟩
  exact ⟨⟨ok,left,((Composition.witness_iff ..).mp w).1⟩,rows uses dates right,
    extract old xs rs n uses dates addr a seed archive ready left right w⟩

end Obligations.Audit.BalanceSelection
