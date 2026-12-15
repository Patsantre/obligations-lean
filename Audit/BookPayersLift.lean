import Audit.BookPayersTrace
namespace Obligations.Audit.BookPayers
open IndependentGuarantee.Variation ReturnCapacity

set_option maxRecDepth 8192
set_option maxHeartbeats 2000000
variable {K : Type} [DecidableEq K]
open ReturnRegister
variable (ls : List (RecoveryLine K)) (cs : List (Row K)) (t : Moment)


theorem noShare (ps : List (Posting K)) (i : K)
    (h : ∀ t, used ps t i = 0) : ∀ p ∈ ps, p.share i = 0 := by
  induction ps with
  | nil => simp
  | cons p ps ih =>
    have head := h p.row.atTime
    simp [used,Surety.Moment.before] at head
    have tail (t : Moment) : used ps t i = 0 := by
      have eq := h t
      simp [used] at eq ⊢
      split at eq <;> omega
    intro q m
    rcases List.mem_cons.mp m with rfl|m
    · omega
    exact ih tail q m

theorem extend (is : List K) (i : K) (m : i ∈ is) (d : distinct is)
    (rs : List (Slice K)) (ps : List (Posting K)) (fit : small rs)
    (ok : accounts is (rs.map remainder) ps) (z : ∀ p ∈ ps, p.share i = 0) :
    ∃ qs, accounts is (rs.map Prod.fst) qs ∧ extract i qs = rs ∧
      ∀ t k, k ≠ i → used qs t k = used ps t k := by
  induction rs generalizing ps with
  | nil =>
    cases ps with
    | nil => exact ⟨[],⟨rfl,by simp⟩,rfl,by simp⟩
    | cons a ps => cases ok.1
  | cons r rs ih =>
    cases ps with
    | nil => cases ok.1
    | cons p ps =>
      have pair := List.cons.inj ok.1
      have h := ok.2 p (.head _)
      have room := fit r (.head _)
      have whole : part is (r.1.amount-r.2) p.share := by
        have e : p.row = remainder r := pair.1
        exact ⟨h.1.trans (congrArg Reimbursement.amount e),h.2⟩
      have big := insert is i m d p.share r.1.amount r.2 room whole
      obtain ⟨qs,⟨eq,law⟩,ex,u⟩ := ih ps (fun a ma => fit a (.tail _ ma))
        ⟨pair.2,fun a ma => ok.2 a (.tail _ ma)⟩ (fun a ma => z a (.tail _ ma))
      let b : Posting K := ⟨r.1,fun k => p.share k + point i r.2 k⟩
      refine ⟨b::qs,⟨by simp [b,eq],?_⟩,?_,?_⟩
      · intro a ma
        rcases List.mem_cons.mp ma with rfl|ma
        · exact big
        exact law _ ma
      · change (b.row,b.share i)::extract i qs = _
        simp [b,ex,z p (.head _),point]
      intro t k ne
      have g := u t k ne
      have e : p.row = remainder r := pair.1
      simp [used,b,point,ne,e,remainder] at g ⊢
      rw [g]

end Obligations.Audit.BookPayers
