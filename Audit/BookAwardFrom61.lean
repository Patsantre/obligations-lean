import Audit.BookAwardRange
namespace Obligations.Audit.BookEarlySale
open Surety BookFill BookFill.ChargeTests ClaimTransfer
set_option maxRecDepth 12288
set_option maxHeartbeats 8000000

private theorem row61 : span allCredits 61 62 := singleCredit 61 rfl

private theorem row62 : span allCredits 62 63 := singleCredit 62 rfl

private theorem row63 : span allCredits 63 64 := singleCredit 63 rfl

private theorem row64 : span allCredits 64 65 := singleCredit 64 rfl

private theorem row65 : span allCredits 65 66 := singleCredit 65 rfl

private theorem row66 : span allCredits 66 67 := singleCredit 66 rfl

private theorem row67 : span allCredits 67 68 := singleCredit 67 rfl

private theorem row68 : span allCredits 68 69 := singleCredit 68 rfl

private theorem row69 : span allCredits 69 70 := singleCredit 69 rfl

private theorem row70 : span allCredits 70 71 := singleCredit 70 rfl

private theorem row71 : span allCredits 71 72 := singleCredit 71 rfl

private theorem row72 : span allCredits 72 73 := singleCredit 72 rfl

private theorem row73 : span allCredits 73 74 := singleCredit 73 rfl

private theorem row74 : span allCredits 74 75 := singleCredit 74 rfl

private theorem row75 : span allCredits 75 76 := singleCredit 75 rfl

private theorem row76 : span allCredits 76 77 := singleCredit 76 rfl

private theorem row77 : span allCredits 77 78 := singleCredit 77 rfl

private theorem row78 : span allCredits 78 79 := singleCredit 78 rfl

private theorem row79 : span allCredits 79 80 := singleCredit 79 rfl

private theorem row80 : span allCredits 80 81 := singleCredit 80 rfl

private theorem row81 : span allCredits 81 82 := singleCredit 81 rfl

private theorem row82 : span allCredits 82 83 := singleCredit 82 rfl

private theorem row83 : span allCredits 83 84 := singleCredit 83 rfl

private theorem row84 : span allCredits 84 85 := singleCredit 84 rfl

private theorem row85 : span allCredits 85 86 := singleCredit 85 rfl

private theorem row86 : span allCredits 86 87 := singleCredit 86 rfl

private theorem row87 : span allCredits 87 88 := singleCredit 87 rfl

private theorem row88 : span allCredits 88 89 := singleCredit 88 rfl

private theorem row89 : span allCredits 89 90 := singleCredit 89 rfl

private theorem row90 : span allCredits 90 91 := singleCredit 90 rfl

theorem awardsFrom61 : span allCredits 61 91 :=
  (joinSpan (joinSpan (joinSpan (joinSpan row61 (joinSpan row62 row63)) (joinSpan (joinSpan row64 row65) (joinSpan row66 row67))) (joinSpan (joinSpan (joinSpan row68 row69) (joinSpan row70 row71)) (joinSpan (joinSpan row72 row73) (joinSpan row74 row75)))) (joinSpan (joinSpan (joinSpan row76 (joinSpan row77 row78)) (joinSpan (joinSpan row79 row80) (joinSpan row81 row82))) (joinSpan (joinSpan (joinSpan row83 row84) (joinSpan row85 row86)) (joinSpan (joinSpan row87 row88) (joinSpan row89 row90)))))

end Obligations.Audit.BookEarlySale
