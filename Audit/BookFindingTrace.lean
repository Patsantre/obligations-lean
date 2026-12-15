import Audit.BookFindingCauses
namespace Obligations.Audit.BookFinding
open IndependentGuarantee.BeneficiaryLiability
set_option maxRecDepth 8192
set_option maxHeartbeats 3000000
open IndependentGuarantee.Variation
open IndependentGuarantee.Presentation (Filing)
variable {Key Party : Type} [DecidableEq Key] [DecidableEq Party]

variable (read : Basis → Except Issue Moment)
def traceOf (gs : List Basis) : Except Issue Causes :=
  gs.mapM fun b => do return (b,← read b)

def sound (gs : List Basis) := ∀ g ∈ gs, ∃ t, read g = .ok t

theorem trace_cons (g : Basis) (gs : List Basis) :
    traceOf read (g::gs) = (do
      let t ← read g
      let rest ← traceOf read gs
      return (g,t)::rest) := by
  unfold traceOf
  rw [List.mapM_cons]
  cases read g <;> rfl

theorem traced (gs : List Basis) (zs : Causes) (e : traceOf read gs = .ok zs) :
    sound read gs ∧ ∀ g t, records zs g t ↔ g ∈ gs ∧ read g = .ok t := by
  induction gs generalizing zs with
  | nil =>
    cases e
    simp [sound,records]
  | cons a gs ih =>
    rw [trace_cons] at e
    cases h : read a <;> rw [h] at e
    · cases e
    cases l : traceOf read gs <;> rw [l] at e
    · cases e
    cases e
    obtain ⟨s,m⟩ := ih _ l
    constructor
    · intro g mem
      rcases List.mem_cons.mp mem with rfl|v
      · exact ⟨_,h⟩
      exact s g v
    intro g t
    simp only [records] at m ⊢
    simp only [List.mem_cons,Prod.mk.injEq,m,or_and_right]
    apply or_congr_left
    by_cases eq : g = a
    · simp [eq,h,eq_comm]
    simp [eq]

theorem available (gs : List Basis) (ok : sound read gs) :
    ∃ zs, traceOf read gs = .ok zs := by
  induction gs with
  | nil => exact ⟨[],rfl⟩
  | cons a gs ih =>
    obtain ⟨t,h⟩ := ok a (.head _)
    obtain ⟨zs,e⟩ := ih fun g m => ok g (.tail _ m)
    exact ⟨(a,t)::zs,by rw [trace_cons,h,e];rfl⟩

theorem uniqueTime {gs : List Basis} {zs : Causes} (e : traceOf read gs = .ok zs) :
    functional zs := by
  have h := (traced read gs zs e).2
  exact fun g t u l r => Except.ok.inj (((h g t).mp l).2.symm.trans ((h g u).mp r).2)

theorem transfer {gs hs : List Basis} (eq : ∀ b, b ∈ gs ↔ b ∈ hs)
    {xs : Causes} (ok : traceOf read gs = .ok xs) :
    ∃ ys, traceOf read hs = .ok ys ∧ equalCauses xs ys := by
  obtain ⟨h,m⟩ := traced read gs xs ok
  obtain ⟨ys,n⟩ := available read hs fun g a => h g ((eq g).mpr a)
  refine ⟨ys,n,?_⟩
  rintro ⟨g,t⟩
  exact (m g t).trans ((and_congr (eq g) Iff.rfl).trans (((traced read hs ys n).2 g t).symm))

end Obligations.Audit.BookFinding
