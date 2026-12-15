import Audit.BookAwardCheck
namespace Obligations.Audit.BookEarlySale
open Surety BookFill BookFill.ChargeTests ClaimTransfer
set_option maxRecDepth 12288
set_option maxHeartbeats 8000000

def allCredits (n : Nat) := interval (awardTest n) 0 151

theorem singleCredit (n : Nat) (verified : allCredits n = true) :
    span allCredits n (n+1) := by
  intro i lo hi
  have : i = n := by omega
  exact this.symm ▸ verified

end Obligations.Audit.BookEarlySale
