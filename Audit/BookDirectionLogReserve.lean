import Audit.BookDirectionLogBank
namespace Obligations.Audit.BookDirectionLog
open IndependentGuarantee.Variation ReturnCapacity ReturnRegister PaymentAllocation
set_option maxRecDepth 8192
set_option maxHeartbeats 2200000
variable {K : Type} [DecidableEq K]
variable (ls : List (RecoveryLine K)) (cs : List (Row K)) (mode : Reading)
    (prior : List (Posting K)) (a : Instruction K)
variable (as_ : List (Instruction K)) (ps qs : List (Posting K))

open DatedObservations

theorem within (p : Posting K) (h : candidate ls cs mode prior a p) (k : K) :
    p.share k ≤ room ls cs mode prior a.row.atTime k := by
  obtain ⟨⟨ne,_⟩,x,⟨_,_,l,r,_⟩,rfl⟩ := h
  by_cases e : k = a.left
  · subst k
    simpa [post,BookPayers.point,ne,before] using l
  by_cases f : k = a.right
  · subst k
    simpa [post,BookPayers.point,e,before] using r
  simp [post,BookPayers.point,e,f]

theorem safe (ord : Ordered (as_.map Instruction.row))
    (h : conforms ls cs .reserve prior as_ ps)
    (bound : ∀ t k, used prior t k ≤ cap ls cs t k)
    (past : ∀ b ∈ as_, ∀ t k, used prior t k ≤ used prior b.row.atTime k) :
    ∀ t k, used ps t k + used prior t k ≤ cap ls cs t k := by
  induction as_ generalizing ps prior with
  | nil =>
    cases ps with
    | nil => simpa [used] using bound
    | cons => cases h
  | cons a tail ih =>
    cases ps with
    | nil => cases h
    | cons p ps =>
      have row := (amounts _ _ _ _ _ _ h.1).1
      have step (t : Moment) (k : K) : used (p::prior) t k ≤ cap ls cs t k := by
        have prev := bound a.row.atTime k
        have lt := past a (.head _) t k
        have lim := within _ _ _ _ _ _ h.1 k
        simp only [room] at lim
        cases e : t.before a.row.atTime with
        | true => simpa [used,row,e] using bound t k
        | false =>
          have m := mono ls cs _ _ e k
          change (if t.before p.row.atTime then used prior t k else p.share k + used prior t k) ≤ _
          rw [row,if_neg (by simp [e])]
          omega
      have seen : ∀ b ∈ tail, ∀ t k, used (p::prior) t k ≤ used (p::prior) b.row.atTime k := by
        intro b mb t k
        have order := ord.1 b.row (List.mem_map.mpr ⟨b,mb,rfl⟩)
        have le := past b (.tail _ mb) t k
        simp only [used,List.foldr,row,order] at le ⊢
        split <;> simp <;> omega
      intro t k
      have endBound := ih _ _ ord.2 h.2 step seen t k
      simp only [used,List.foldr] at endBound ⊢
      split at endBound <;> split <;> first | contradiction | omega

theorem reserved (eq : as_.map Instruction.row = free cs)
    (h : replay ls cs .reserve [] as_ = .ok ps)
    (named : ∀ t k, direct cs t k ≤ gross ls t k) :
    settled ls cs .reserve as_ ps := by
  have con := (replay_iff ..).mp h
  refine ⟨eq,con,?_,fun t k => ?_⟩
  · rw [←eq]
    exact registered _ _ _ _ _ _ con
  have ord : Ordered (as_.map Instruction.row) := eq.symm ▸ ordered cs
  have lim := safe ls cs [] as_ ps ord con (by intros; exact Nat.zero_le _)
    (by intros; exact Nat.le_refl _) t k
  have le := (cap_spec ls cs t k _).mp lim t (by simp [Surety.Moment.before])
  unfold spare at le
  have := named t k
  omega

end Obligations.Audit.BookDirectionLog
