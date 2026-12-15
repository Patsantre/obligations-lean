import Audit.BookCreditorCutsRoute
namespace Obligations.Audit.BookCreditorCuts
open PluralObligation SolidaryCreditors BookPriorityClaim
set_option maxHeartbeats 3000000
set_option maxRecDepth 8192
variable {n face : Nat}

def parties (many : 2 ≤ n) : Parties (Option (Fin n)) n :=
  ⟨many,some,fun _ _ h => Option.some.inj h,none,fun _ => by simp⟩

variable (t : Terms n) (p : Bool) (day : Nat) (i : Fin n) (ds : List (Demand n))
variable (many : 2 ≤ n) (d : Division n face) (cash : Nat)

def start (n face : Nat) : External n face := Account.start .solidaryCreditors

def accepted (face : Nat) :=
  receive (start n face) (parties many) t ds (date t p day ds) i (some i) .authorized cash =
    .ok ⟨(start n face).post i cash,⟨i,face⟩,cash-face⟩

theorem paid (nominal : Nat) :
    accepted t p day i ds many cash nominal ↔ direct t p day i ds ∧ nominal ≤ cash := by
  have cap : (start n nominal).creditable i cash = min cash nominal := by
    simp [start,Account.creditable,Account.claimAmount,Account.start,Account.remaining,Account.received]
  unfold accepted direct receive
  cases e : direction t ds (date t p day ds) with
  | competing => simp [checkRecipient,bind,Except.bind]
  | free =>
    simp [checkRecipient,parties,bind,Except.bind,pure,Except.pure,cap]
    omega
  | one j =>
    by_cases v : j = i
    · subst j
      simp [checkRecipient,parties,bind,Except.bind,pure,Except.pure,cap]
      omega
    simp [checkRecipient,parties,bind,Except.bind,pure,Except.pure,v]

def internal (xs : List (Fin n × Nat)) :=
  ledger (distribute (⟨i,face⟩ : Receipt n) d) xs

def settled :=
  (∀ j, ((start n face).post i cash).claimAmount j = 0) ∧
  ∀ xs, balanced (internal i d xs) ∧
    ∀ j, (internal i d xs).book.claimAmount j =
      (if j = i then 0 else d.amount j) - paidTo xs j

theorem distribution (h : face ≤ cash) : settled i d cash := by
  refine ⟨release (start n face) i cash (by simpa [start,Account.start,Account.remaining,Account.received] using h),?_⟩
  intro xs
  obtain ⟨u,v⟩ := retained (r := ⟨i,face⟩) d
  obtain ⟨a,b⟩ := transfers _ u xs
  exact ⟨a,fun j => (b j).trans (by rw [v])⟩

variable (pool : List (Demand n)) (a b : Log n)

def solution :=
  (∃ ds, joint t pool a b ds ∧ accepted t p day i ds many cash face) ∧ settled i d cash

theorem solutionExact :
    (possible t pool a b p day i && decide (face ≤ cash)) = true ↔
      solution t p day i many d cash pool a b := by
  rw [Bool.and_eq_true,possibleExact,decide_eq_true_eq]
  constructor
  · rintro ⟨⟨ds,u,v⟩,h⟩
    exact ⟨⟨ds,u,(paid ..).mpr ⟨v,h⟩⟩,distribution i d cash h⟩
  rintro ⟨⟨ds,u,v⟩,_⟩
  obtain ⟨w,h⟩ := (paid ..).mp v
  exact ⟨⟨ds,u,w⟩,h⟩

end Obligations.Audit.BookCreditorCuts
