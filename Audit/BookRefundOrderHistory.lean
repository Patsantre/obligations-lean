import Audit.BookRefundOrderChoice
namespace Obligations.Audit.BookRefundOrder
open BookRefund PaymentAllocation
open PaymentDischargeConsistency (room)
open Surety (Moment)
open ClaimTransfer.Statutory (Evidence)
set_option maxRecDepth 8192
set_option maxHeartbeats 2000000

def wiresOf (ss : List Step) := ss.map Step.wire

def pairAt (cut : Moment) (c d : Case) (s : Step) : Amounts :=
  ⟨usage (actual cut c) s.wire.id,usage (actual cut d) s.wire.id⟩

def initial (c d : Case) : Amounts := ⟨c.p.portion,d.p.portion⟩
def finalPair (c d : Case) : Amounts := ⟨c.remaining,d.remaining⟩

def follows (x : Step → Amounts) : List Step → Amounts → Prop
  | [],_ => True
  | s::ss,b => permitted s b (x s) ∧ follows x ss (deduct b (x s))

def replay (x : Step → Amounts) : List Step → Amounts → Bool
  | [],_ => true
  | s::ss,b => (assign s b).toOption == some (x s) && replay x ss (deduct b (x s))

def finish (x : Step → Amounts) : List Step → Amounts → Amounts
  | [],b => b
  | s::ss,b => finish x ss (deduct b (x s))

def compute : List Step → Amounts → Except (String × Issue) Amounts
  | [],b => .ok b
  | s::ss,b => match assign s b with
    | .error e => .error (s.wire.id,e)
    | .ok r => compute ss (deduct b r)

variable (x : Step → Amounts) (ss : List Step) (b : Amounts)

theorem replay_exact : replay x ss b = true ↔ follows x ss b := by
  induction ss generalizing b with
  | nil => simp [replay,follows]
  | cons s ss ih =>
    rw [replay,follows,Bool.and_eq_true,ih,← assign_exact]
    cases assign s b <;> simp [Except.toOption]

theorem run (h : follows x ss b) : compute ss b = .ok (finish x ss b) := by
  induction ss generalizing b with
  | nil => rfl
  | cons s ss ih =>
    rw [compute,finish,(assign_exact ..).mpr h.1]
    exact ih _ h.2

theorem per_step (y : Step → Amounts) (h : follows x ss b) (g : follows y ss b) :
    ∀ s ∈ ss, x s = y s := by
  induction ss generalizing b with
  | nil => intro s m; cases m
  | cons s ss ih =>
    have eq := split_unique _ _ _ _ h.1 g.1
    intro t m
    cases m with
    | head => exact eq
    | tail _ mem =>
      have a := h.2
      rw [eq] at a
      exact ih _ a g.2 t mem

theorem sum_component (f g : String → Nat)
    (eq : ∀ s, x s = ⟨f s.wire.id,g s.wire.id⟩)
    (h : follows x ss b) :
    (finish x ss b).first + BookApportion.sum f (numbers (wiresOf ss)) = b.first ∧
    (finish x ss b).second + BookApportion.sum g (numbers (wiresOf ss)) = b.second := by
  induction ss generalizing b with
  | nil => exact ⟨rfl,rfl⟩
  | cons s ss ih =>
    obtain ⟨a,c,_⟩ := amounts _ _ _ h.1
    have prev := ih _ h.2
    rw [finish]
    change _ + (f s.wire.id + BookApportion.sum f (numbers (wiresOf ss))) = _ ∧
      _ + (g s.wire.id + BookApportion.sum g (numbers (wiresOf ss))) = _
    have e : (x s).first = f s.wire.id := congrArg Amounts.first (eq s)
    have j : (x s).second = g s.wire.id := congrArg Amounts.second (eq s)
    omega

end Obligations.Audit.BookRefundOrder
