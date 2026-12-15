import Audit.BookRevisitKnowledge
namespace Obligations.Audit.BookDirectionLog
open IndependentGuarantee.Variation ReturnCapacity ReturnRegister PaymentAllocation
set_option maxRecDepth 8192
set_option maxHeartbeats 2200000
variable {K : Type} [DecidableEq K]

inductive Reading where
  | current | reserve
  deriving DecidableEq

structure Instruction (K : Type) where
  row : Row K
  left : K
  right : K
  facts : BookImpute.Pair

inductive Gap where
  | pair | intention (why : BookImpute.Gap) | units (why : Unresolved)
  | schedule | account
  deriving DecidableEq

def applies (f : BookImpute.Pair) (b : Amounts) (n : Nat) (x : Amounts) :=
  ∃ o, BookImpute.choose f = .ok o ∧ o.Allows b n x

def divide (f : BookImpute.Pair) (b : Amounts) (n : Nat) : Except Gap Amounts :=
  match BookImpute.choose f with
  | .error e => .error (.intention e)
  | .ok o => match o.allocate b n with
    | .error e => .error (.units e)
    | .ok x => .ok x.val

theorem divide_iff (f : BookImpute.Pair) (b : Amounts) (n : Nat) (x : Amounts) :
    divide f b n = .ok x ↔ applies f b n x := by
  constructor
  · unfold divide
    cases h : BookImpute.choose f with
    | error => simp
    | ok o =>
      simp only
      cases o.allocate b n with
      | error => simp
      | ok y =>
        intro k
        have eq : y.val = x := Except.ok.inj k
        exact ⟨o,h,eq ▸ y.property⟩
  rintro ⟨o,h,ok⟩
  simp [divide,h,o.allocate_complete b n x ok]

theorem designated (f : BookImpute.Pair) (b x : Amounts) (n : Nat)
    (s : Side) (form : BookImpute.Form) (t : BookImpute.Time)
    (yes : t = .before ∨ t = .during ∨ t = .prompt) :
    divide {f with notice := .sent form s (some true) t} b n = .ok x ↔
      (Order.only s).Allows b n x := by
  rw [divide_iff,applies,BookImpute.priority _ _ _ _ yes]
  simp

end Obligations.Audit.BookDirectionLog
