import Audit.BookRefundCase
namespace Obligations.Audit.BookRefund
open BookUndue BookApportion
open Surety (Moment)
open ClaimTransfer.Statutory (Evidence)
set_option maxRecDepth 8192
set_option maxHeartbeats 2000000

structure Wire where
  id : String
  time : Moment
  sender : String
  receiver : String
  units : Nat
  purposes : List String
  deriving DecidableEq

def matchesWire (c : Case) (r : Row) (w : Wire) :=
  r.id = w.id ∧ r.right = c.t.id ∧ c.t.id ∈ w.purposes ∧
  r.time = w.time ∧ r.event.fromParty = w.sender ∧ r.event.toParty = w.receiver
instance (c : Case) (r : Row) (w : Wire) : Decidable (matchesWire c r w) := by
  unfold matchesWire; infer_instance

def usage : List Row → Amounts
  | [] => fun _ => 0
  | r::rs => BookCoheir.add (BookCoheir.single r.id r.event.units) (usage rs)

def numbers (ws : List Wire) := ws.map Wire.id

def funds : List Wire → Nat
  | [] => 0
  | w::ws => w.units + funds ws

variable (cut seen : Moment) (os : Sources) (cs : List Case) (ws : List Wire)

def links (c : Case) :=
  ∀ r ∈ actual cut c, ∃ w ∈ ws, matchesWire c r w

def backed :=
  distinct (ids cs) ∧ distinct (numbers ws) ∧
  (∀ c ∈ cs, approved cut seen os c ∧ links cut ws c) ∧
  ∀ w ∈ ws, w.id ∉ ids cs ∧ usage (entries cut cs) w.id ≤ w.units

def audit :=
  uniqueNames (ids cs) && uniqueNames (numbers ws) &&
  cs.all (fun c => check cut seen os c &&
    (actual cut c).all (fun r => ws.any (fun w => decide (matchesWire c r w)))) &&
  ws.all (fun w => decide (w.id ∉ ids cs ∧ usage (entries cut cs) w.id ≤ w.units))

theorem audit_exact : audit cut seen os cs ws = true ↔ backed cut seen os cs ws := by
  simp only [audit,backed,links,Bool.and_eq_true,names,List.all_eq_true,List.any_eq_true,
    decide_eq_true_eq,check_exact,and_assoc]

theorem referenced (ok : backed cut seen os cs ws) :
    ∀ r ∈ entries cut cs, r.id ∈ numbers ws := by
  intro r h
  have included : ∃ c ∈ cs, r ∈ actual cut c := by
    clear ok
    induction cs with
    | nil => cases h
    | cons c cs ih =>
      change r ∈ actual cut c ++ entries cut cs at h
      simp only [ChoiceLossBook.mem_append] at h
      rcases h with a|a
      · exact ⟨c,.head _,a⟩
      obtain ⟨d,b,e⟩ := ih a
      exact ⟨d,.tail _ b,e⟩
  obtain ⟨c,m,hit⟩ := included
  obtain ⟨w,a,b⟩ := (ok.2.2.1 c m).2 _ hit
  exact List.mem_map.mpr ⟨w,a,b.1.symm⟩

theorem itemized (rs : List Row) (ks : List String) (h : distinct ks)
    (m : ∀ r ∈ rs, r.id ∈ ks) : sum (usage rs) ks = total rs := by
  induction rs with
  | nil => induction ks <;> simp_all [usage,total,sum,distinct]
  | cons r rs ih =>
    rw [usage,BookCoheir.sum_add,BookCoheir.single_sum _ h,if_pos (m _ (.head _)),
        ih (fun a hit => m a (.tail _ hit))]
    rfl

end Obligations.Audit.BookRefund
