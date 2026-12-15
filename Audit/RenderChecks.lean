import Audit.PriceLabels
import Audit.StatementReady

namespace Obligations.Audit.RenderChecks
open ClaimTransfer PriceLabels Delay
open Surety (Moment)
open Subsidiary (Portion)
variable {P I : Type} [DecidableEq P] [DecidableEq I]

def Clean (face : Nat) (xs : List (EndOfPerformance String P)) :=
  ∀ e ∈ xs, e.part.lo ≤ e.part.hi ∧ e.part.hi ≤ face ∧ ∀ y ∈ xs, y.id = e.id → y = e

theorem prepend (face : Nat) (xs : List (EndOfPerformance String P)) (e : EndOfPerformance String P)
    (prior : Clean face xs) (lo : e.part.lo ≤ e.part.hi) (hi : e.part.hi ≤ face)
    (fresh : ∀ y ∈ xs, y.id ≠ e.id) : Clean face (e :: xs) := by
  intro x m
  rcases List.mem_cons.mp m with rfl | old
  · refine ⟨lo,hi,?_⟩
    intro y n eq
    rcases List.mem_cons.mp n with rfl | mem
    · rfl
    exact False.elim (fresh y mem eq)
  obtain ⟨l,h,u⟩ := prior x old
  refine ⟨l,h,?_⟩
  intro y n eq
  rcases List.mem_cons.mp n with rfl | mem
  · exact False.elim (fresh x old eq.symm)
  exact u y mem eq

def posts (x : PricePoint) (scope : Subsidiary.Portion) (previous : Nat) :=
  if x.leg = .identity then decide (0 < x.amount)
  else decide ((x.span scope previous).lo < (x.span scope previous).hi)

theorem enabled (x : PricePoint) (scope : Subsidiary.Portion) (prev : Nat)
    (h : posts x scope prev = true) :
    eligible x = true ∧ (x.span scope prev).lo ≤ (x.span scope prev).hi := by
  cases x with
  | mk leg key time amount =>
    cases leg <;> simp [posts,eligible,PricePoint.span] at h ⊢ <;> omega

theorem fold (ref : Damages.Ref String P) (scope : Subsidiary.Portion) (face : Nat)
    (xs : List PricePoint) (s : PriceCursor P)
    (unique : Unique code (xs.filter eligible))
    (bounds : ∀ x ∈ xs, ∀ prev, (x.span scope prev).hi ≤ face)
    (prior : Clean face s.ends)
    (fresh : ∀ x ∈ xs.filter eligible, ∀ y ∈ s.ends, y.id ≠ code x) :
    Clean face (xs.foldl (PriceCursor.advance ref scope) s).ends := by
  induction xs generalizing s with
  | nil => exact prior
  | cons x xs ih =>
    let next := PriceCursor.advance ref scope s x
    have tail (z) (m : z ∈ xs.filter eligible) : z ∈ (x :: xs).filter eligible :=
      List.mem_filter.mpr ⟨.tail _ (List.mem_filter.mp m).1,(List.mem_filter.mp m).2⟩
    have distinct : Unique code (xs.filter eligible) := by
      cases h : eligible x <;> simp [List.filter,h,Unique] at unique
      · exact unique
      exact unique.2
    apply ih next distinct (fun y m => bounds y (.tail _ m))
    · cases h : posts x scope (s.last x.leg) with
      | false =>
        have same : next.ends = s.ends := by
          unfold posts at h
          simp only [next,PriceCursor.advance,h,if_false,Bool.false_eq_true]
        rw [same]
        exact prior
      | true =>
        obtain ⟨ok,lo⟩ := enabled _ _ _ h
        have absent := fresh x (List.mem_filter.mpr ⟨.head _,ok⟩)
        unfold posts at h
        simp only [next,PriceCursor.advance,h,if_true]
        exact prepend _ _ _ prior lo (bounds x (.head _) _) absent
    intro z m y n
    cases h : posts x scope (s.last x.leg) with
    | false =>
      unfold posts at h
      simp only [next,PriceCursor.advance,h,if_false,Bool.false_eq_true] at n
      exact fresh z (tail _ m) y n
    | true =>
      have ok := (enabled _ _ _ h).1
      unfold posts at h
      simp only [next,PriceCursor.advance,h,if_true] at n
      rcases List.mem_cons.mp n with rfl | old
      · simp only [List.filter,ok] at unique
        exact (unique.1 z m).symm
      exact fresh z (tail _ m) y old

variable (c : Denominated P I) (t : Moment) (g : Option GrantedPart)

theorem upper (grant : c.grant t = .ok g) (xs : List PricePoint)
    (obs : c.observations t g = .ok xs) (x : PricePoint) (m : x ∈ xs) (prev : Nat) :
    (x.span (c.scope g) prev).hi ≤ c.chain.base.claim.quantity := by
  cases g with
  | none =>
    obtain ⟨eq,h⟩ := PriceBefore.prior c t xs obs x m
    simpa [PricePoint.span,eq] using h
  | some transfer =>
    have fit := ChainBalance.bounds c t transfer grant xs obs
    obtain ⟨a,b,d,f,_⟩ := fit
    have cap := ChainGrant.nominal c t transfer grant
    have vis := PriceObservations.visible c t _ x ((PriceObservations.observations c t _ xs obs x).mp m)
    have le (k : PriceLeg) (leg : x.leg = k) (other : k ≠ .identity) :
        x.amount ≤ PriceMaxima.peak t k xs :=
      (PriceBounds.upper t k xs _).mp (Nat.le_refl _) x m leg
        (Or.resolve_left vis (fun eq => other (leg.symm.trans eq)))
    have eq : c.scope (some transfer) = transfer.part := rfl
    rw [eq]
    cases h : x.leg with
    | prior =>
      have bound := le _ h (by decide)
      simp [PricePoint.span,h]; omega
    | acquired =>
      have bound := le _ h (by decide)
      simp [PricePoint.span,h]; omega
    | retained =>
      have bound := le _ h (by decide)
      simp [PricePoint.span,h]; omega
    | identity => simpa [PricePoint.span,h] using cap

theorem snapshot (d : Discharge.Duty String P) (ok : c.snapshot t = .ok (g,d)) :
    EndChecks.Checks d.case t := by
  obtain ⟨grant,xs,obs,eq⟩ := c.snapshot_trace _ _ _ ok
  subst d
  have clean : Clean c.chain.base.claim.quantity (c.render t g xs) :=
    fold _ _ _ xs {} (distinct c t g xs obs) (upper c t g grant xs obs)
      (by simp [Clean]) (by simp)
  intro e m _ _
  obtain ⟨lo,hi,unique⟩ := clean e m
  refine ⟨lo,hi,?_⟩
  apply Bool.eq_false_iff.mpr
  intro bad
  obtain ⟨y,n,f⟩ := List.any_eq_true.mp bad
  simp at f
  exact f.2 (unique y n f.1.1.2)

end Obligations.Audit.RenderChecks
