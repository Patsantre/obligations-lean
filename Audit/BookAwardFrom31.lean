import Audit.BookAwardRange
namespace Obligations.Audit.BookEarlySale
open Surety BookFill BookFill.ChargeTests ClaimTransfer
set_option maxRecDepth 12288
set_option maxHeartbeats 8000000

private theorem row31 : span allCredits 31 32 := singleCredit 31 rfl

private theorem row32 : span allCredits 32 33 := singleCredit 32 rfl

private theorem row33 : span allCredits 33 34 := singleCredit 33 rfl

private theorem row34 : span allCredits 34 35 := singleCredit 34 rfl

private theorem row35 : span allCredits 35 36 := singleCredit 35 rfl

private theorem row36 : span allCredits 36 37 := singleCredit 36 rfl

private theorem row37 : span allCredits 37 38 := singleCredit 37 rfl

private theorem row38 : span allCredits 38 39 := singleCredit 38 rfl

private theorem row39 : span allCredits 39 40 := singleCredit 39 rfl

private theorem row40 : span allCredits 40 41 := singleCredit 40 rfl

private theorem row41 : span allCredits 41 42 := singleCredit 41 rfl

private theorem row42 : span allCredits 42 43 := singleCredit 42 rfl

private theorem row43 : span allCredits 43 44 := singleCredit 43 rfl

private theorem row44 : span allCredits 44 45 := singleCredit 44 rfl

private theorem row45 : span allCredits 45 46 := singleCredit 45 rfl

private theorem row46 : span allCredits 46 47 := singleCredit 46 rfl

private theorem row47 : span allCredits 47 48 := singleCredit 47 rfl

private theorem row48 : span allCredits 48 49 := singleCredit 48 rfl

private theorem row49 : span allCredits 49 50 := singleCredit 49 rfl

private theorem row50 : span allCredits 50 51 := singleCredit 50 rfl

private theorem row51 : span allCredits 51 52 := singleCredit 51 rfl

private theorem row52 : span allCredits 52 53 := singleCredit 52 rfl

private theorem row53 : span allCredits 53 54 := singleCredit 53 rfl

private theorem row54 : span allCredits 54 55 := singleCredit 54 rfl

private theorem row55 : span allCredits 55 56 := singleCredit 55 rfl

private theorem row56 : span allCredits 56 57 := singleCredit 56 rfl

private theorem row57 : span allCredits 57 58 := singleCredit 57 rfl

private theorem row58 : span allCredits 58 59 := singleCredit 58 rfl

private theorem row59 : span allCredits 59 60 := singleCredit 59 rfl

private theorem row60 : span allCredits 60 61 := singleCredit 60 rfl

theorem awardsFrom31 : span allCredits 31 61 :=
  (joinSpan (joinSpan (joinSpan (joinSpan row31 (joinSpan row32 row33)) (joinSpan (joinSpan row34 row35) (joinSpan row36 row37))) (joinSpan (joinSpan (joinSpan row38 row39) (joinSpan row40 row41)) (joinSpan (joinSpan row42 row43) (joinSpan row44 row45)))) (joinSpan (joinSpan (joinSpan row46 (joinSpan row47 row48)) (joinSpan (joinSpan row49 row50) (joinSpan row51 row52))) (joinSpan (joinSpan (joinSpan row53 row54) (joinSpan row55 row56)) (joinSpan (joinSpan row57 row58) (joinSpan row59 row60)))))

end Obligations.Audit.BookEarlySale
