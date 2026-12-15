import Audit.ChoiceConsistency
namespace Obligations.Audit.BookStart
open ChoiceOfPerformance FacultativeTiming Consistency

structure Course where
  formed : Nat
  due : Nat
  start : Option Nat
  credit : Option Nat
  ordered : formed ≤ due
  validStart : ∀ b, start = some b → formed ≤ b
  validCredit : ∀ c, credit = some c → ∃ b, start = some b ∧ b ≤ c

inductive Policy where
  | byDeadline | lateAllowed
  deriving DecidableEq

def begun (c : Course) (r : Policy) (day : Nat) : Bool :=
  c.start.any fun b => b ≤ day && (b ≤ c.due || r == .lateAllowed)

def finished (c : Course) (r : Policy) (day : Nat) :=
  begun c r day && c.credit.any (· ≤ day)

inductive State where
  | waiting | claimMain | replacing | discharged
  deriving DecidableEq

def state (c : Course) (r : Policy) (day : Nat) :=
  if begun c r day then
    if finished c r day then State.discharged else .replacing
  else if c.due < day then .claimMain else .waiting

variable (c : Course) (r : Policy) (day : Nat)

theorem started :
    begun c r day = true ↔ ∃ b, c.start = some b ∧ b ≤ day ∧ (b ≤ c.due ∨ r = .lateAllowed) := by
  cases e : c.start <;> simp [begun,e,Option.any]

theorem closed :
    finished c r day = true ↔ ∃ b k, c.start = some b ∧ c.credit = some k ∧
      (b ≤ c.due ∨ r = .lateAllowed) ∧ k ≤ day := by
  have whenPaid : c.credit.any (· ≤ day) = true ↔ ∃ k, c.credit = some k ∧ k ≤ day := by
    cases e : c.credit <;> simp [e,Option.any]
  rw [finished,Bool.and_eq_true,started,whenPaid]
  constructor
  · rintro ⟨⟨b,h,_,v⟩,k,p,t⟩
    exact ⟨b,k,h,p,v,t⟩
  rintro ⟨b,k,h,p,v,t⟩
  obtain ⟨x,g,le⟩ := c.validCredit k p
  cases Option.some.inj (h.symm.trans g)
  exact ⟨⟨b,h,Nat.le_trans le t,v⟩,k,p,t⟩

theorem claim_iff : state c r day = .claimMain ↔ c.due < day ∧ begun c r day = false := by
  cases e : begun c r day <;> cases f : finished c r day <;> simp [state,e,f]

theorem after_start (h : begun c r day = true) (next : Nat) (later : day ≤ next) :
    state c r next ≠ .claimMain := by
  obtain ⟨b,e,t,v⟩ := (started ..).mp h
  have g := (started c r next).mpr ⟨b,e,Nat.le_trans t later,v⟩
  simp [claim_iff,g]

theorem finality (h : state c r day = .discharged) (next : Nat) (later : day ≤ next) :
    state c r next = .discharged := by
  have eq (n : Nat) : state c r n = .discharged ↔ finished c r n = true := by
    cases x : begun c r n <;> cases y : c.credit.any (fun k => decide (k ≤ n)) <;>
      simp [state,finished,x,y] <;> split <;> simp
  obtain ⟨b,k,h,p,v,t⟩ := (closed ..).mp ((eq day).mp h)
  exact (eq next).mpr ((closed ..).mpr ⟨b,k,h,p,v,Nat.le_trans t later⟩)

theorem divergence :
    state c .byDeadline day ≠ state c .lateAllowed day ↔
      ∃ b, c.start = some b ∧ c.due < b ∧ b ≤ day := by
  cases h : c.start with
  | none => simp [state,begun,h,Option.any]
  | some b =>
    by_cases timely : b ≤ c.due <;> by_cases seen : b ≤ day <;>
      simp [state,finished,begun,h,Option.any,timely,seen]
    all_goals repeat' split
    all_goals first | omega | simp <;> omega

end Obligations.Audit.BookStart
