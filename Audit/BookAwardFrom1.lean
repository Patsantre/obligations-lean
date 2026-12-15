import Audit.BookAwardRange
namespace Obligations.Audit.BookEarlySale
open Surety BookFill BookFill.ChargeTests ClaimTransfer
set_option maxRecDepth 12288
set_option maxHeartbeats 8000000

private theorem row1 : span allCredits 1 2 := singleCredit 1 rfl

private theorem row2 : span allCredits 2 3 := singleCredit 2 rfl

private theorem row3 : span allCredits 3 4 := singleCredit 3 rfl

private theorem row4 : span allCredits 4 5 := singleCredit 4 rfl

private theorem row5 : span allCredits 5 6 := singleCredit 5 rfl

private theorem row6 : span allCredits 6 7 := singleCredit 6 rfl

private theorem row7 : span allCredits 7 8 := singleCredit 7 rfl

private theorem row8 : span allCredits 8 9 := singleCredit 8 rfl

private theorem row9 : span allCredits 9 10 := singleCredit 9 rfl

private theorem row10 : span allCredits 10 11 := singleCredit 10 rfl

private theorem row11 : span allCredits 11 12 := singleCredit 11 rfl

private theorem row12 : span allCredits 12 13 := singleCredit 12 rfl

private theorem row13 : span allCredits 13 14 := singleCredit 13 rfl

private theorem row14 : span allCredits 14 15 := singleCredit 14 rfl

private theorem row15 : span allCredits 15 16 := singleCredit 15 rfl

private theorem row16 : span allCredits 16 17 := singleCredit 16 rfl

private theorem row17 : span allCredits 17 18 := singleCredit 17 rfl

private theorem row18 : span allCredits 18 19 := singleCredit 18 rfl

private theorem row19 : span allCredits 19 20 := singleCredit 19 rfl

private theorem row20 : span allCredits 20 21 := singleCredit 20 rfl

private theorem row21 : span allCredits 21 22 := singleCredit 21 rfl

private theorem row22 : span allCredits 22 23 := singleCredit 22 rfl

private theorem row23 : span allCredits 23 24 := singleCredit 23 rfl

private theorem row24 : span allCredits 24 25 := singleCredit 24 rfl

private theorem row25 : span allCredits 25 26 := singleCredit 25 rfl

private theorem row26 : span allCredits 26 27 := singleCredit 26 rfl

private theorem row27 : span allCredits 27 28 := singleCredit 27 rfl

private theorem row28 : span allCredits 28 29 := singleCredit 28 rfl

private theorem row29 : span allCredits 29 30 := singleCredit 29 rfl

private theorem row30 : span allCredits 30 31 := singleCredit 30 rfl

theorem awardsFrom1 : span allCredits 1 31 :=
  (joinSpan (joinSpan (joinSpan (joinSpan row1 (joinSpan row2 row3)) (joinSpan (joinSpan row4 row5) (joinSpan row6 row7))) (joinSpan (joinSpan (joinSpan row8 row9) (joinSpan row10 row11)) (joinSpan (joinSpan row12 row13) (joinSpan row14 row15)))) (joinSpan (joinSpan (joinSpan row16 (joinSpan row17 row18)) (joinSpan (joinSpan row19 row20) (joinSpan row21 row22))) (joinSpan (joinSpan (joinSpan row23 row24) (joinSpan row25 row26)) (joinSpan (joinSpan row27 row28) (joinSpan row29 row30)))))

end Obligations.Audit.BookEarlySale
