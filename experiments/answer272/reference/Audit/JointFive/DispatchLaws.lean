import Audit.JointFive.Dispatch
namespace Obligations.Audit.JointFive.Dispatch
open IndependentGuarantee.Commencement
open BookDispatch (orderAt le)

def CompatibleTimes (q : Call) (i j : Nat) : Prop :=
  q.evidence = .simultaneous → orderAt q.sent i = orderAt q.presented j

theorem simultaneous_iff (s t : Stamp) :
    coincidence s t = true ↔ ∃ i j, orderAt s i = orderAt t j := by
  obtain ⟨d,a⟩ := s
  obtain ⟨e,b⟩ := t
  cases a <;> cases b <;> simp [coincidence,orderAt]

theorem not_fixed (s t : Stamp) (b : Bool)
    (h : BookDispatch.strict s t ≠ .ok (!b)) :
    ∃ i j, decide (le (orderAt s i) (orderAt t j)) = b := by
  apply Classical.byContradiction
  intro absent
  apply h
  apply (BookDispatch.precise s t _).mpr
  intro i j
  have fail : decide (le (orderAt s i) (orderAt t j)) ≠ b :=
    fun eq => absent ⟨i,j,eq⟩
  cases b <;> cases test : decide (le (orderAt s i) (orderAt t j)) <;> simp_all

/-- Полное множество возможных отношений «уже отправлена» на всех
достройках независимо неизвестных времён или при доказанном совпадении. -/
theorem exact (q : Call) (b : Bool) :
    b ∈ orders q ↔ ∃ i j, CompatibleTimes q i j ∧
      decide (le (orderAt q.sent i) (orderAt q.presented j)) = b := by
  obtain ⟨s,t,e⟩ := q
  cases e
  · simp only [orders,comparison,CompatibleTimes,show (Evidence.independent = .simultaneous) = False from propext (iff_false_intro (by intro h; contradiction)),false_implies,true_and]
    cases a : BookDispatch.strict s t with
    | ok p =>
      have all := (BookDispatch.precise s t p).mp a
      constructor
      · intro h
        have h' : b = p := by simpa using h
        exact ⟨0,0,(all 0 0).trans h'.symm⟩
      · rintro ⟨i,j,h⟩
        have h' := h.symm.trans (all i j)
        simp [h']
    | error e =>
      exact ⟨fun _ => not_fixed s t b (by rw [a]; intro h; contradiction),
        fun _ => by cases b <;> simp⟩
  · simp only [orders,CompatibleTimes,true_implies]
    constructor
    · intro h
      split at h
      · next ok =>
        obtain ⟨i,j,eq⟩ := (simultaneous_iff ..).mp ok
        have yes : b = true := by simpa using h
        exact ⟨i,j,eq,by rw [eq,yes];simp [le]⟩
      · contradiction
    · rintro ⟨i,j,eq,h⟩
      have ok := (simultaneous_iff s t).mpr ⟨i,j,eq⟩
      have yes : b = true := by rw [←h,eq];simp [le]
      simp [ok,yes]

theorem independent_unknown (d k : Nat) (pos : 0 < k) :
    let q : Call := ⟨⟨d,none⟩,⟨d,none⟩,.independent⟩
    orders q = [false,true] ∧ limits q k = [0,k] ∧ askOrder q k = true ∧
    limits q 0 = [0] ∧ askOrder q 0 = false := by
  cases k with
  | zero => contradiction
  | succ n =>
    have o : orders ⟨⟨d,none⟩,⟨d,none⟩,.independent⟩ = [false,true] := by
      simp [orders,comparison,BookDispatch.strict]
    simp only [askOrder,limits,o]
    simp [amount,List.eraseDups,List.eraseDups.loop,List.elem]

theorem proved_same (d k : Nat) :
    limits ⟨⟨d,none⟩,⟨d,none⟩,.simultaneous⟩ k = [k] := by
  simp [limits,orders,coincidence,amount,List.eraseDups,List.eraseDups.loop]

theorem alternatives (q : Call) : orders q = [] ∨ orders q = [false] ∨
    orders q = [true] ∨ orders q = [false,true] := by
  obtain ⟨s,t,e⟩ := q
  cases e
  · cases h : comparison s t with
    | ok b => cases b <;> simp [orders,h]
    | error e => simp [orders,h]
  · cases h : coincidence s t <;> simp [orders,h]

theorem limit_exact (q : Call) (n k : Nat) :
    n ∈ limits q k ↔ ∃ b ∈ orders q, amount k b = n := by
  rcases alternatives q with h|h|h|h
  all_goals cases k <;>
    simp [limits,h,amount,List.eraseDups,List.eraseDups.loop,List.elem,eq_comm,or_comm]
  constructor
  · rintro (h0|h1)
    · exact ⟨false,h0⟩
    · exact ⟨true,h1⟩
  · rintro ⟨b,eq⟩
    cases b
    · exact Or.inl eq
    · exact Or.inr eq

theorem ask_exactly (q : Call) (k : Nat) :
    askOrder q k = true ↔ orders q = [false,true] ∧ 0 < k := by
  rcases alternatives q with h|h|h|h
  all_goals cases k <;> simp [askOrder,limits,h,amount,List.eraseDups,List.eraseDups.loop,List.elem]

theorem possible_limit (q : Call) (n k : Nat) :
    n ∈ limits q k ↔ ∃ i j, CompatibleTimes q i j ∧
      n = amount k (decide (le (orderAt q.sent i) (orderAt q.presented j))) := by
  rw [limit_exact]
  constructor
  · rintro ⟨b,mem,rfl⟩
    obtain ⟨i,j,ok,eq⟩ := (exact q b).mp mem
    exact ⟨i,j,ok,by rw [eq]⟩
  · rintro ⟨i,j,ok,rfl⟩
    exact ⟨_,(exact q _).mpr ⟨i,j,ok,rfl⟩,rfl⟩

end Obligations.Audit.JointFive.Dispatch
