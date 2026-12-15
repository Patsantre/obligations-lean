import Audit.BookDirectionLogPosting
namespace Obligations.Audit.BookDirectionLog
open IndependentGuarantee.Variation ReturnCapacity ReturnRegister PaymentAllocation
set_option maxRecDepth 8192
set_option maxHeartbeats 2200000
variable {K : Type} [DecidableEq K]
variable (ls : List (RecoveryLine K)) (cs : List (Row K)) (mode : Reading)
    (prior : List (Posting K)) (a : Instruction K)
variable (as_ : List (Instruction K)) (ps qs : List (Posting K))

def conforms : List (Posting K) → List (Instruction K) → List (Posting K) → Prop
  | _,[],[] => True
  | prev,r::rs,p::tail => candidate ls cs mode prev r p ∧ conforms (p::prev) rs tail
  | _,_,_ => False

def replay : List (Posting K) → List (Instruction K) → Except Gap (List (Posting K))
  | _,[] => .ok []
  | prev,r::rs =>
    match next ls cs mode prev r with
    | .error gap => .error gap
    | .ok p => (replay (p::prev) rs).map (p :: ·)

theorem replay_iff :
    replay ls cs mode prior as_ = .ok ps ↔ conforms ls cs mode prior as_ ps := by
  induction as_ generalizing prior ps with
  | nil => cases ps <;> simp [replay,conforms]
  | cons r rs ih =>
    rw [replay]
    cases e : next ls cs mode prior r with
    | error err => cases ps <;> simp [conforms,←next_iff,e]
    | ok p =>
      simp only
      cases ps with
      | nil => cases replay ls cs mode (p::prior) rs <;> simp [conforms,Except.map]
      | cons q tail =>
        rw [conforms,←next_iff,e,←ih]
        by_cases same : p = q
        · subst q
          cases replay ls cs mode (p::prior) rs <;> simp [Except.map]
        cases replay ls cs mode (p::prior) rs <;> simp [Except.map,same]

theorem registered (h : conforms ls cs mode prior as_ ps) :
    accounts (ids ls cs) (as_.map Instruction.row) ps := by
  induction as_ generalizing prior ps with
  | nil => cases ps <;> simp [conforms,accounts] at *
  | cons a as_ ih =>
    cases ps with
    | nil => cases h
    | cons p ps =>
      obtain ⟨r,m,z⟩ := amounts _ _ _ _ _ _ h.1
      obtain ⟨e,tail⟩ := ih _ _ h.2
      refine ⟨by simp [r,e],?_⟩
      intro q mem
      rcases List.mem_cons.mp mem with rfl|mem
      · exact ⟨m.trans (congrArg Reimbursement.amount r.symm),z⟩
      exact tail q mem

end Obligations.Audit.BookDirectionLog
