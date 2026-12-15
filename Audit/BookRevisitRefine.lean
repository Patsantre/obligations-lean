import Audit.BookRevisitSupport
namespace Obligations.Audit.BookRevisit
open IndependentGuarantee.Variation ReturnCapacity ReturnRegister
open BookPayers (Slice extract completes)
set_option maxRecDepth 8192
set_option maxHeartbeats 2000000
variable {K : Type} [DecidableEq K]
variable (ls : List (RecoveryLine K)) (old new : List (Row K))

def refines := free old = free new ∧ ∀ t i, direct old t i ≤ direct new t i

theorem transfer (ps : List (Posting K)) (ok : Legal ls old ps) (eq : free old = free new) :
    accounts (ids ls new) (free new) ps := by
  refine ⟨ok.1.1.trans eq,?_⟩
  intro p m
  have h := supported_share ls old ps ok p m
  refine ⟨(unchanged_sum ls new old _ h).trans (ok.1.2 p m).1,?_⟩
  intro i miss
  exact Classical.byContradiction fun pos => miss (present _ _ _ (h i pos))

theorem restrict (h : refines old new) (ps : List (Posting K)) (ok : Legal ls new ps) :
    Legal ls old ps :=
  ⟨transfer ls new old ps ok h.1.symm,fun t i =>
    Nat.le_trans (Nat.add_le_add_right (h.2 t i) _) (ok.2 t i)⟩

theorem survives (h : refines old new) (ps : List (Posting K)) (ok : Legal ls old ps) :
    Legal ls new ps ↔ ∀ t i, direct new t i - direct old t i ≤
      gross ls t i - (direct old t i + used ps t i) := by
  constructor
  · intro revised t i
    have := revised.2 t i
    omega
  intro funds
  refine ⟨transfer _ _ _ _ ok h.1,fun t i => ?_⟩
  have := funds t i
  have := ok.2 t i
  omega

theorem narrowing (h : refines old new) (i : K) (zs : List (Slice K))
    (ok : completes ls new i zs) : completes ls old i zs := by
  obtain ⟨ps,good,eq⟩ := ok
  exact ⟨ps,restrict _ _ _ h ps good,eq⟩

theorem inherited (h : refines old new) (P : List (Posting K) → Prop)
    (all : ∀ ps, Legal ls old ps → P ps) : ∀ ps, Legal ls new ps → P ps :=
  fun ps ok => all ps (restrict _ _ _ h ps ok)

end Obligations.Audit.BookRevisit
