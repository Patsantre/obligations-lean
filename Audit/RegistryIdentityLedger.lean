import Audit.RegistryIdentitySearch

namespace Obligations.Audit.RegistryIdentity
open Consistency Composition Paragraphs ParagraphSources ParagraphFields LocalVariants RegistrySearch
open Surety (Moment)
variable {I C E H R K : Type} {V : K → Type}
variable (refs : I → Reference C E) (d : Data refs H R K V)
  (domain : Assessment H R → Prop) (a : Assessment H R)
variable [DecidableEq C] [DecidableEq E] (ids : List I) (all : ∀ i, i ∈ ids)
  (valid : ∀ i, validUse (row refs d i) a)
variable [∀ k, DecidableEq (V k)] (keys : List K) (fields : ∀ k, k ∈ keys)
  (seed : ∀ s, Evidence (bundle refs d a ids s) a) (fallback : Outcome K V)

variable (o : Outcome K V)

def failures := (groups refs ids).filter fun s =>
  !(RegistryBranches.lines (bundle refs d a ids s) a (seed s)).any
    (RegistryViews.agrees (V := V) ids keys o)

theorem failure_iff (s : Slot refs) :
    s ∈ failures refs d a ids keys seed o ↔
      used refs d a s ∧ ¬ ∃ x, explains refs d a o s x := by
  let u := bundle refs d a ids s
  have good := groupedValid refs d a ids all valid s
  have yes : (RegistryBranches.lines u a (seed s)).any
      (RegistryViews.agrees (V := V) ids keys o) = true ↔
      (used refs d a s → ∃ x, explains refs d a o s x) := by
    rw [List.any_eq_true]
    constructor
    · rintro ⟨r,m,pass⟩ on
      obtain ⟨x,q,h⟩ := ((RegistryBranches.member u a _ good r).mp m).1
        ((present_iff _ _ _ _ all s).mpr on)
      have fit := (RegistryViews.agrees_iff _ _ all fields o r).mp pass
      rw [← h] at fit
      exact ⟨x,q,(fits refs d a s x o).mp fit⟩
    intro ok
    by_cases active : used refs d a s
    · obtain ⟨x,q,fit⟩ := ok active
      refine ⟨write refs d a s x,(RegistryBranches.member u a _ good _).mpr ?_,
        (RegistryViews.agrees_iff _ _ all fields o _).mpr ((fits _ _ _ _ _ _).mpr fit)⟩
      exact ⟨fun _ => ⟨x,q,rfl⟩,fun no => False.elim (no ((present_iff _ _ _ _ all s).mpr active))⟩
    exact ⟨fun _ => none,(RegistryBranches.member u a _ good _).mpr
      ⟨fun on => False.elim (active ((present_iff _ _ _ _ all s).mp on)),fun _ => rfl⟩,
      (RegistryViews.agrees_iff _ _ all fields o _).mpr (by intro p v h; contradiction)⟩
  rw [failures,List.mem_filter,and_iff_right (cover refs ids all s)]
  change (!_) = true ↔ _
  dsimp only [u] at yes
  rw [Bool.not_eq_true',← Bool.not_eq_true,yes]
  exact Classical.not_imp_iff_and_not

theorem ledger_iff :
    failures refs d a ids keys seed o = [] ↔
      ∃ locals, Witness (model refs d domain) a (o,locals) := by
  rw [exact]
  have eq := failure_iff refs d a ids all valid keys fields seed o
  constructor
  · intro empty s on
    apply Classical.byContradiction
    intro no
    have m := (eq s).mpr ⟨on,no⟩
    rw [empty] at m
    contradiction
  intro ok
  cases h : failures refs d a ids keys seed o with
  | nil => rfl
  | cons s rest =>
    obtain ⟨on,no⟩ := (eq s).mp (by rw [h]; exact .head _)
    exact False.elim (no (ok s on))

end Obligations.Audit.RegistryIdentity
