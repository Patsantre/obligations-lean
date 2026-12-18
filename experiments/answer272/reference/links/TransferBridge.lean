import CompareLaw
namespace After
open Ledger Ledger.Allocation Ledger.Balance
set_option autoImplicit false
set_option maxHeartbeats 7000000

def mode : Whole.Reading → Nat
  | .author => 0
  | .inclusive => 1
  | .other => 2

def stamp (w : Whole.Transfer) : Time := ⟨w.asOf,0,w.known,0,mode w.mode⟩

theorem same_scope259 (w : Whole.Transfer) :
    w.prepare = .ok w.rule ↔
      Calendar (stamp w) w.basis w.opens w.due w.service w.declaration := by
  simp only [Whole.Transfer.prepare,Calendar,stamp]
  split
  · rename_i h
    simp [Whole.Transfer.calendar] at h
    simp;omega
  · rename_i h
    simp [Whole.Transfer.calendar] at h
    split
    · rename_i k
      simp at k
      simp;omega
    · rename_i k
      simp at k
      simp;omega

theorem old_bars (w : Whole.Transfer) :
    decide (¬Bar (mode w.mode) w.basis w.opens w.due w.service w.declaration) =
    (!w.barred) := by
  apply Bool.eq_iff_iff.mpr
  have inv (b : Bool) : ((!b) = true) ↔ b = false := by cases b <;> simp
  simp only [decide_eq_true_eq,inv]
  cases h : w.mode with
  | author => rw [Whole.Transfer.author _ h]; simp [Bar,mode];omega
  | inclusive => rw [Whole.Transfer.inclusive _ h];simp [Bar,mode];omega
  | other => rw [Whole.Transfer.other _ h];simp [Bar,mode];omega

theorem line259 (avail block : Bool) (r : Row) :
    Licensed (settlement true true (!block) 10 60 40 (put avail 50)) r ↔
      Whole.Transfer.ledger avail block r = true := by
  rw [Whole.Transfer.posting]
  unfold settlement
  rw [singleton_iff]
  cases avail <;> cases block <;> rfl

def full (w : Whole.Transfer) : Row :=
  [1,w.asOf,0,w.known,0,mode w.mode,w.basis,w.opens,w.due,w.service,w.declaration]

theorem whole_gate (w : Whole.Transfer) :
    expanded259 (full w) =
    transferBook (stamp w) w.basis w.opens w.due w.service w.declaration askP259 :=
  extended259 _ _ _ _ _ _ _ _ (by cases w.mode <;> decide)

theorem agree259 (w : Whole.Transfer) (good : w.prepare = .ok w.rule) :
    Agrees (expanded259 (full w)) w.rule := by
  have h := (same_scope259 w).mp good
  rw [whole_gate,prepared _ _ _ _ _ _ h]
  have bar : decide (¬Bar (stamp w).mode w.basis w.opens w.due w.service w.declaration) =
      (!w.barred) := old_bars w
  have liveClaim : (if w.opens ≤ (stamp w).cut then 50 else 0) = put w.available 50 := by
    simp [stamp,put,Whole.Transfer.available]
  rw [bar,liveClaim]
  apply law _ (by rfl) _ (Whole.Transfer.regular w)
  · intro r
    simp [Branch.Entries,openCase,line259,Has,Whole.Transfer.rule]
  · exact fun r _ n => scalar 4 r n

theorem short259 (c k m b o d : Nat) :
    expanded259 [1,c,0,k,0,m,b,o,d] = expanded259 [1,c,0,k,0,m,b,o,d,10,20] := rfl

end After
