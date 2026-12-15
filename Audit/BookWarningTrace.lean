import Audit.BookWarningStep
namespace Obligations.Audit.BookWarning
open Surety
variable {K P : Type} [DecidableEq K] [DecidableEq P]

def replay (s : LedgerState) : List Transfer → Option LedgerState
  | [] => some s
  | e :: es => (step s e).bind fun t => replay t es

def ledger (a : RefundAccount P) : List Transfer → Option (RefundAccount P)
  | [] => some a
  | e :: es => (a.collect (kind e.party) e.day e.cash).toOption.bind fun b => ledger b es

theorem faithful (a : RefundAccount P) (es : List Transfer) :
    (ledger a es).map view = replay (view a) es := by
  induction es generalizing a with
  | nil => rfl
  | cons e es ih =>
    rw [ledger,replay,← projected]
    cases (a.collect (kind e.party) e.day e.cash).toOption with
    | none => rfl
    | some b => exact ih b

def allowed (choice : Surety.Remedy) (p : Path) :=
  match p with
  | .creditorToSurety => choice = Surety.Remedy.refundFromCreditor
  | _ => choice = Surety.Remedy.recourseAgainstDebtor

theorem single_path (s : LedgerState) (es : List Transfer) (t : LedgerState)
    (ok : replay s es = some t) :
    t.choice = s.choice ∧ ∀ e ∈ es, 0 < e.cash → allowed s.choice e.party := by
  induction es generalizing s with
  | nil => simp [replay] at ok; simp [ok]
  | cons e es ih =>
    simp only [replay,step] at ok
    split at ok
    next h =>
      have changed : (update s e).choice = s.choice := by unfold update; split <;> rfl
      obtain ⟨eq,u⟩ := ih (update s e) ok
      rw [changed] at eq u
      refine ⟨eq,?_⟩
      intro r m x
      rcases List.mem_cons.mp m with a|m
      · subst r
        have b := h.2
        cases he : e.party <;> cases hc : s.choice <;> simp [due,he,hc,allowed] at b ⊢ <;> omega
      exact u r m x
    next => contradiction

end Obligations.Audit.BookWarning
