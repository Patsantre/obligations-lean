import Audit.BookWarningCutsPlea
namespace Obligations.Audit.BookWarningCuts
open Surety BookWarning
set_option maxHeartbeats 5000000
set_option maxRecDepth 8192
set_option quotPrecheck false
variable {K P : Type} [DecidableEq K] [DecidableEq P]

theorem invariant (es : List Transfer) (s t : LedgerState)
    (ok : replay s es = some t) (a : s.toDebtor ≤ s.toSurety) (b : s.toSurety ≤ s.repeated) :
    t.toDebtor ≤ t.toSurety ∧ t.toSurety ≤ s.repeated := by
  induction es generalizing s with
  | nil => simp [replay] at ok; subst t; exact ⟨a,b⟩
  | cons e es ih =>
    simp only [replay,step] at ok
    split at ok
    next h =>
      have x := h.2
      have same : (update s e).repeated = s.repeated := by unfold update; split <;> rfl
      rw [← same]
      apply ih (update s e) ok
      all_goals cases z : e.party <;> simp only [update,z] <;>
        simp only [due,z] at x <;> split at x <;> omega
    contradiction

variable (pair : ConsecutivePayments K P) (out : PostedPayments K P)
  (n : PaymentNotice) (day : Nat) (es : List Transfer)
local notation "D" => pair.suretyPayment.day
local notation "R" => out.repeated

theorem credited (run : pair.post = .ok out) :
    out.file.paid D = pair.opening.paid D + out.creditedFromSurety ∧
    out.creditedFromSurety + R ≤ pair.suretyPayment.amount := by
  obtain ⟨_,a,b,_,_,rfl⟩ := BookChronology.posted pair out run
  constructor
  · simp [BookChronology.finish,BookChronology.first,RecoveryFile.paid,received,List.foldl_append]
  · simp only [BookChronology.finish,splitPayment]
    omega

def choiceOK (r : Surety.Remedy) := (replay (initial day R r) es).isSome

def ready := D ≤ day ∧ 0 < R ∧ n.awareness pair.debtorPayment.day D = .uninformed

def refundOK := decide (D ≤ day ∧ 0 < R ∧ n.awareness pair.debtorPayment.day D = .uninformed) &&
  (choiceOK out day es .refundFromCreditor || choiceOK out day es .recourseAgainstDebtor)

def settled :=
  ready pair out n day ∧ ∃ r a b,
    pair.elect n day r = .ok a ∧ ledger a es = some b ∧
    b.recoveredByDebtor ≤ b.collectedBySurety ∧ b.collectedBySurety ≤ R ∧
    out.file.paid D + b.collectedBySurety ≤ pair.opening.paid D + pair.suretyPayment.amount ∧
    ((∀ u, works day R es u → u = r) ↔ ∃ e ∈ es, 0 < e.cash)

theorem choiceExact (r : Surety.Remedy) : choiceOK out day es r = true ↔ works day R es r := by
  unfold choiceOK works
  cases replay (initial day R r) es <;> simp

theorem refundExact (run : pair.post = .ok out) :
    refundOK pair out n day es = true ↔ settled pair out n day es := by
  simp only [refundOK,Bool.and_eq_true,Bool.or_eq_true,decide_eq_true_eq,choiceExact]
  constructor
  · rintro ⟨⟨d,v,w⟩,x⟩
    have any : ∃ r, works day R es r := x.elim (fun h => ⟨_,h⟩) (fun h => ⟨_,h⟩)
    obtain ⟨r,h⟩ := any
    obtain ⟨a,b,o,p⟩ := (ledger_iff pair n day r out run d v w es).mpr h
    have start := elected pair n day r out run d v w
    rw [o] at start
    have eq : view a = initial day R r := Option.some.inj start
    have t := faithful a es
    rw [p,eq] at t
    have limits := invariant es (initial day R r) (view b) t.symm (Nat.le_refl _) (Nat.zero_le _)
    change b.recoveredByDebtor ≤ b.collectedBySurety ∧ b.collectedBySurety ≤ R at limits
    refine ⟨⟨d,v,w⟩,r,a,b,o,p,limits.1,limits.2,?_,unique_choice _ _ _ _ h⟩
    obtain ⟨l,u⟩ := credited _ _ run
    omega
  rintro ⟨⟨d,v,w⟩,r,a,b,o,p,_⟩
  have h := (ledger_iff pair n day r out run d v w es).mp ⟨a,b,o,p⟩
  refine ⟨⟨d,v,w⟩,?_⟩
  cases r
  · exact Or.inl h
  · exact Or.inr h

end Obligations.Audit.BookWarningCuts
