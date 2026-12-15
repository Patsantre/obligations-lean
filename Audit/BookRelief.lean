import Audit.BookReviewFile
import Audit.BookReviewPolicy
namespace Obligations.Audit.BookRelief
open BookElection ChoiceTiming Consistency Composition
variable {P : Type} (f : File P)
local instance canSelect : DecidablePred (options f).available :=
  fun p => inferInstanceAs (Decidable (p = (pair f).main ∨ p = (pair f).substitute))

inductive Branch where | cash | work deriving DecidableEq

def subject : Branch → Content Act
  | .cash => (pair f).main
  | .work => (pair f).substitute

structure Journal (f : File P) where
  rows : List (Event (Content Act))
  ordered : Bool

variable (j : Journal f)

def candidate (s : Branch) :=
  let v := some (f.requested,subject f s)
  v ∈ BookReview.picks (options f) (limit f) {} f.formed f.requested j.rows ∧
  (j.ordered = true →
    BookReview.value (options f) (limit f) {} f.formed f.requested j.rows = v)

def declaration (s : Branch) :=
  let a := options f
  ∃ e, ChoiceCalendarOrder.earliest a (limit f) {} f.formed f.requested j.rows e ∧
    e.day = f.requested ∧
    Witness (ChoiceConsistency.alternative (Content Act))
      (ElectionDeclaration.assessment a e.priorStage e.initiative e.selected
        ⟨f.requested,0⟩ ⟨f.requested,0⟩) (some (subject f s)) ∧
    (j.ordered = true → BookReview.value a (limit f) {} f.formed f.requested j.rows =
      some (f.requested,subject f s))

theorem candidate_exact (s : Branch) :
    candidate f j s ↔ declaration f j s ∧ alternativeLaw f (subject f s) := by
  unfold candidate
  dsimp only
  rw [BookReview.registered_pick _ _ _ _ _ _ _ _ ⟨f.requested,0⟩]
  constructor
  · rintro ⟨⟨e,mem,day,w⟩,order⟩
    refine ⟨⟨e,mem,day,w,order⟩,fixes f _ ?_⟩
    cases s
    · exact Or.inl rfl
    · exact Or.inr rfl
  · rintro ⟨⟨e,mem,day,w,order⟩,_⟩
    exact ⟨⟨e,mem,day,w⟩,order⟩

theorem ordered_unique (seq : j.ordered = true) (s t : Branch)
    (a : candidate f j s) (b : candidate f j t) : s = t := by
  have eq := (Prod.mk.inj (Option.some.inj ((a.2 seq).symm.trans (b.2 seq)))).2
  cases s <;> cases t <;> first | rfl | cases eq

structure Credit (f : File P) where
  day : Nat
  after : f.requested ≤ day
  offered : Nat
  event : Money.PaymentEvent ⟨f.amount,offered⟩

variable (c : Credit f) (h : Hearing f) (record : PerformanceInKind.CourtRecord (hearing f h))

def payment (day : Nat) : Money.PaymentEvent ⟨f.amount,c.offered⟩ :=
  if c.day ≤ day then c.event else .proposed

def unpaid (day : Nat) := (payment f c day).balance

def cashDuty : Obligation P Act := ⟨f.buyer,f.seller,(pair f).main⟩

theorem cash_exact (day : Nat) :
    Money.remainingClaim (cashDuty f) Act.pay ⟨f.amount,c.offered⟩ rfl (payment f c day) =
      Money.paymentDuty f.buyer f.seller Act.pay (unpaid f c day) := rfl

structure State where
  money : Nat
  workOpen : Bool
  penalty : Nat
  deriving DecidableEq, Repr

def pending (day : Nat) := match h.performance with
  | .pending => true
  | .fulfilled e => decide (day < e.day)

def state (s : Branch) (day : Nat) : State :=
  match s with
  | .cash => ⟨unpaid f c day,false,0⟩
  | .work => ⟨0,pending f h day,accrued f h record day⟩

theorem pending_exact (day : Nat) (after : h.day ≤ day) :
    pending f h day = true ↔ (hearing f h).obligation.DueAndOutstanding day := by
  have le := Nat.le_trans (Nat.le_of_lt f.missed) (Nat.le_trans h.afterRequest after)
  cases eq : h.performance <;> simp [pending,hearing,DatedDuty.DueAndOutstanding,eq,le]

end Obligations.Audit.BookRelief
