import Audit.BookFillOffsetWindow
namespace Obligations.Audit.BookFill.ChargeTests
open Surety BookReadings BookSanctionTests BookChronology
open BookPaymentLiabilityTests (c)
open BookSuretyPayment (last)

def joint (q : BookSanctions.Case String String) (i n : Nat) (x : Option Nat) :=
  ∃ z, thirteen pay q ⟨none,.prohibited⟩ [suit] 2000 100 c 2100 out cut 7 1000 x i Tests.tail n z

theorem preserve (q : BookSanctions.Case String String) (ok : BookSanctions.valid q)
    (i n : Nat) (x : Option Nat) : joint q i n x ↔ assessment q n x := by
  obtain ⟨run,first,second,_⟩ := raw
  exact projection pay q ⟨none,.prohibited⟩ [suit] 2000 100 c 2100 out cut 7 1000 x i Tests.tail n
    ok (by decide) (last pay out 2100 2000 run first second)

theorem offset_confirmed (i n : Nat) (x : Option Nat) :
    joint (ctx policy) i n x ↔ n = 700 ∧ x = some 16 :=
  (preserve _ checked i n x).trans (confirmed n x)

theorem offset_pending (i n x : Nat) :
    joint (ctx pending) i n (some x) ↔ n = 700 ∧ 12 ≤ x ∧ x ≤ 39 :=
  (preserve _ before i n _).trans (pending_range n x)

theorem offset_gap (i : Nat) (x : Option Nat) :
    (joint (ctx tiny) i 700 x ↔ x = none) ∧ (joint alternate i 700 x ↔ x = some 1) :=
  ⟨(preserve _ tiny_ok i 700 x).trans (tiny_gap x).1,
   (preserve _ alternate_ok i 700 x).trans (tiny_gap x).2⟩

end Obligations.Audit.BookFill.ChargeTests
