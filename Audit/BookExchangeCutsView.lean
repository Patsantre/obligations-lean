import Audit.BookTriggerCutsComplete
import Audit.BookSynallagmaTests
namespace Obligations.Audit.BookExchangeCuts
open ReciprocalPerformance BookSynallagma BookLodgeTrace BookLodging BookDepositCuts Deposit
set_option maxHeartbeats 4000000
set_option maxRecDepth 8192
variable {P A : Type} (s : Exchange P A) (j : Journal) (f : File)

def view (d : Nat) : Journal := j ++ [⟨.customer,d,amount f d⟩]

theorem goods (d : Nat) : delivered s (view j f d) d = delivered s j d := by
  simp [delivered,view,supplied,List.foldl_append]

theorem money (d : Nat) :
    paid s (view j f d) d = min (s.count*s.unitPrice) (paid s j d + amount f d) := by
  simp [paid,view,supplied,List.foldl_append,Exchange.total]
  omega

def limit (d : Nat) :=
  min (remaining s (view j f d) .customer d) (uncovered s (view j f d) d)

theorem limitExact (d : Nat) :
    limit s j f d = s.count*s.unitPrice - max (delivered s j d) (paid s j d + amount f d) := by
  have bal := partition s (view j f d) d
  rw [goods,money] at bal
  change s.count*s.unitPrice - paid s (view j f d) d = limit s j f d + _ at bal
  rw [money] at bal
  have b := (bounded s j d).1
  omega

theorem grows (a b : Nat) (le : a ≤ b) (m : amount f a ≤ amount f b) :
    limit s j f b ≤ limit s j f a := by
  have p : paid s j a ≤ paid s j b := BookClock.grows s j .customer le
  have u : delivered s j a ≤ delivered s j b :=
    Nat.mul_le_mul_right _ (BookClock.grows s j .provider le)
  rw [limitExact,limitExact]
  omega

def fits (sent stop cancelled : Nat) :=
  ∀ d, sent ≤ d → d ≤ stop → compatibleCut s (view j f d) d cancelled

def pivot (sent stop : Nat) :=
  match calculate f with
  | some q => match q.phase with
    | .returned k _ => if sent < k ∧ k ≤ stop then k-1 else stop
    | _ => stop
  | none => stop

def ceiling (sent stop : Nat) :=
  min (limit s j f stop) (limit s j f (pivot f sent stop))

end Obligations.Audit.BookExchangeCuts
