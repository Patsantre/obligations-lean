import Audit.ChainBook

namespace Obligations.Audit.UnassignedRetention
open ClaimTransfer LedgerGrid FileFlow SeriesOpening
open Surety (Moment)
variable {P I : Type} [DecidableEq P] [DecidableEq I] {n : Nat}

def Origin (s : ChainState String P n) :=
  s.account.retained = 0 ∨ ∃ x ∈ s.stages, x.finding.passes = true

theorem payment (s b : ChainState String P n) (prior : Origin s)
    (stages : b.stages = s.stages) (paid : AccountFlow.Paid s.account b.account) :
    Origin b := by
  unfold Origin
  rw [stages]
  exact prior.imp_left (fun zero => Nat.eq_zero_of_le_zero (Nat.le_trans paid.2.1 (Nat.le_of_eq zero)))

theorem rejected (f : File String P I) (a b : Account String P f.claim.quantity)
    (ok : f.move a = .ok b) (bad : b.finding.passes = false) : b.retained = a.retained := by
  simp only [File.move,pure,Except.pure,ok_bind] at ok
  obtain ⟨found,_,h⟩ := (bind_ok ..).mp ok
  cases pass : found.passes with
  | false =>
    simp only [pass,Bool.not_false,if_true] at h
    cases h
    rfl
  | true =>
    simp only [pass,Bool.not_true,Bool.false_eq_true,if_false] at h
    obtain ⟨_,_,u⟩ := (bind_ok ..).mp h
    obtain ⟨d,_,e⟩ := (bind_ok ..).mp u
    by_cases zero : d.assigned = 0
    · rw [if_pos zero] at e; cases e; rfl
    rw [if_neg zero] at e
    have eq := RejectedMove.finding _ _ _ _ e
    change b.finding = found at eq
    rw [eq,pass] at bad
    contradiction

private theorem append (s b : ChainState String P n) (prior : Origin s) (x : Stage String P)
    (stages : b.stages = s.stages ++ [x]) (keep : b.account.retained = s.account.retained) :
    Origin b := by
  unfold Origin
  rw [stages,keep]
  rcases prior with z | ⟨y,m,yes⟩
  · exact .inl z
  exact .inr ⟨y,List.mem_append_of_mem_left _ m,yes⟩

set_option maxHeartbeats 1000000 in
theorem moveStep (c : Series String P I) (s b : State c) (p : NextTransfer String P) (prior : Origin s)
    (ok : c.applyMove s p = .ok b) : Origin b := by
  simp only [Series.applyMove,ok_bind,err_bind,pure,Except.pure] at ok
  split at ok
  · rename_i h
    obtain ⟨u,act,e⟩ := (bind_ok ..).mp ok
    cases e
    have empty : s.stages = [] := by cases eq : s.stages <;> simp [eq,List.isEmpty] at h ⊢
    have zero : s.account.retained = 0 := by simpa [Origin,empty] using prior
    cases pass : u.finding.passes with
    | true => exact Or.inr ⟨_,.head _,pass⟩
    | false => exact Or.inl ((rejected c.base s.account u act pass).trans zero)
  split at ok
  all_goals repeat' first | split at ok | contradiction
  all_goals
    obtain ⟨finding,_,h⟩ := (bind_ok ..).mp ok
    split at h
    · cases h; exact append s _ prior _ rfl rfl
    obtain ⟨d,_,e⟩ := (bind_ok ..).mp h
    split at e
    · cases e; exact append s _ prior _ rfl rfl
    obtain ⟨a,act,eq⟩ := (bind_ok ..).mp e
    cases eq
    exact append s _ prior _ rfl (IdentityFlow.acquisition _ _ _ _ act).1

theorem zero (price : Denominated P I) (cut : Moment) (a : State price.chain)
    (grant : price.grant cut = .ok none) (actual : price.chain.atTime cut = .ok a) :
    a.account.retained = 0 := by
  have empty := ChainBook.noPassed price cut a grant actual
  rw [eq_compute] at actual
  unfold compute at actual
  obtain ⟨ps,_,h⟩ := (bind_ok ..).mp actual
  obtain ⟨rs,_,h⟩ := (bind_ok ..).mp h
  have result := RunInvariant.resume (c := price.chain) (prop := Origin)
    ⟨moveStep price.chain,payment⟩ ps rs (start price.chain) a (Or.inl rfl) h
  rcases result with z | ⟨x,m,yes⟩
  · exact z
  have hit : x ∈ StageBound.accepted a.stages := List.mem_filter.mpr ⟨m,yes⟩
  rw [empty] at hit
  contradiction

end Obligations.Audit.UnassignedRetention
