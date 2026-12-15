import Audit.BookFindingAward
namespace Obligations.Audit.BookFinding
open IndependentGuarantee.BeneficiaryLiability
set_option maxRecDepth 8192
set_option maxHeartbeats 3000000
open IndependentGuarantee.Variation
open IndependentGuarantee.Presentation (Filing)
variable {Key Party : Type} [DecidableEq Key] [DecidableEq Party]

variable (f : IndependentGuarantee.Variation.File Key Party) (m : Recourse Key Party)
  (d : Dossier Key Party) (asOf : Moment)

def old (fs more : List Finding) (t : Moment) :=
  ∀ b ∈ visible more t, ∃ a ∈ visible fs t, a.knownAt.before b.knownAt = false ∧
    b.knownAt.before a.knownAt = true

theorem appendVisible (fs more : List Finding) (t : Moment) :
    visible (more ++ fs) t = visible more t ++ visible fs t := by
  unfold visible
  induction more with
  | nil => rfl
  | cons a l ih =>
    simp only [List.cons_append,List.filter_cons,ih]
    split <;> rfl

theorem member {a : Finding} {xs ys : List Finding} : a ∈ xs ++ ys ↔ a ∈ xs ∨ a ∈ ys := by
  induction xs with
  | nil => simp
  | cons b l ih => simp only [List.cons_append,List.mem_cons,ih,or_assoc]

theorem past_recent {fs more : List Finding} {t : Moment} (h : old fs more t) (z : Finding) :
    recent (visible (more ++ fs) t) z ↔ recent (visible fs t) z := by
  rw [appendVisible]
  constructor
  · rintro ⟨m,latest⟩
    refine ⟨?_,fun b n => latest b (member.mpr (.inr n))⟩
    rcases member.mp m with u|v
    · obtain ⟨a,n,_,e⟩ := h z u
      have bad := latest a (member.mpr (.inr n))
      simp [byTime,e] at bad
    exact v
  rintro ⟨m,latest⟩
  refine ⟨member.mpr (.inr m),?_⟩
  intro b e
  rcases member.mp e with u|v
  · obtain ⟨a,n,l,_⟩ := h b u
    exact chain (a := b.knownAt) (b := a.knownAt) (by simp [byTime,l]) (latest a n)
  exact latest b v

theorem past {fs more : List Finding} {t : Moment} (h : old fs more t) :
    unchanged (actual fs t) (actual (more ++ fs) t) := by
  have errors : actual fs t = .error .conflictingEvidence ↔
      actual (more ++ fs) t = .error .conflictingEvidence := by
    simp only [clash_iff,clash,past_recent h]
  rcases casesAt fs t with ⟨l,e⟩|⟨a,m,⟨e,c⟩|⟨e,_⟩⟩
  · have empty : visible more t = [] := by
      cases k : visible more t with
      | nil => rfl
      | cons b bs =>
        obtain ⟨_,n,_⟩ := h b (by rw [k];exact .head _)
        rw [l] at n;cases n
    rw [e,(absent _ _).mpr (by rw [appendVisible,l,empty];rfl)]
    exact rfl
  · rcases casesAt (more ++ fs) t with ⟨l,_⟩|⟨y,p,⟨u,_⟩|⟨u,_⟩⟩
    · have k := ((past_recent h a).mpr m).1
      rw [l] at k;cases k
    · have recentY := (past_recent h y).mp p
      have eq := recent_eq m recentY
      rw [e,u]
      exact ⟨eq,c a m.1 y recentY.1 rfl eq.symm⟩
    have bad := errors.mpr u
    rw [e] at bad;cases bad
  rw [e,errors.mp e]
  exact rfl

end Obligations.Audit.BookFinding
