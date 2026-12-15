import Audit.BookAwardRange
namespace Obligations.Audit.BookEarlySale
open Surety BookFill BookFill.ChargeTests ClaimTransfer
set_option maxRecDepth 12288
set_option maxHeartbeats 8000000

private theorem row541 : span allCredits 541 542 := singleCredit 541 rfl

private theorem row542 : span allCredits 542 543 := singleCredit 542 rfl

private theorem row543 : span allCredits 543 544 := singleCredit 543 rfl

private theorem row544 : span allCredits 544 545 := singleCredit 544 rfl

private theorem row545 : span allCredits 545 546 := singleCredit 545 rfl

private theorem row546 : span allCredits 546 547 := singleCredit 546 rfl

private theorem row547 : span allCredits 547 548 := singleCredit 547 rfl

private theorem row548 : span allCredits 548 549 := singleCredit 548 rfl

private theorem row549 : span allCredits 549 550 := singleCredit 549 rfl

private theorem row550 : span allCredits 550 551 := singleCredit 550 rfl

private theorem row551 : span allCredits 551 552 := singleCredit 551 rfl

private theorem row552 : span allCredits 552 553 := singleCredit 552 rfl

private theorem row553 : span allCredits 553 554 := singleCredit 553 rfl

private theorem row554 : span allCredits 554 555 := singleCredit 554 rfl

private theorem row555 : span allCredits 555 556 := singleCredit 555 rfl

private theorem row556 : span allCredits 556 557 := singleCredit 556 rfl

private theorem row557 : span allCredits 557 558 := singleCredit 557 rfl

private theorem row558 : span allCredits 558 559 := singleCredit 558 rfl

private theorem row559 : span allCredits 559 560 := singleCredit 559 rfl

private theorem row560 : span allCredits 560 561 := singleCredit 560 rfl

private theorem row561 : span allCredits 561 562 := singleCredit 561 rfl

private theorem row562 : span allCredits 562 563 := singleCredit 562 rfl

private theorem row563 : span allCredits 563 564 := singleCredit 563 rfl

private theorem row564 : span allCredits 564 565 := singleCredit 564 rfl

private theorem row565 : span allCredits 565 566 := singleCredit 565 rfl

private theorem row566 : span allCredits 566 567 := singleCredit 566 rfl

private theorem row567 : span allCredits 567 568 := singleCredit 567 rfl

private theorem row568 : span allCredits 568 569 := singleCredit 568 rfl

private theorem row569 : span allCredits 569 570 := singleCredit 569 rfl

private theorem row570 : span allCredits 570 571 := singleCredit 570 rfl

theorem awardsFrom541 : span allCredits 541 571 :=
  (joinSpan (joinSpan (joinSpan (joinSpan row541 (joinSpan row542 row543)) (joinSpan (joinSpan row544 row545) (joinSpan row546 row547))) (joinSpan (joinSpan (joinSpan row548 row549) (joinSpan row550 row551)) (joinSpan (joinSpan row552 row553) (joinSpan row554 row555)))) (joinSpan (joinSpan (joinSpan row556 (joinSpan row557 row558)) (joinSpan (joinSpan row559 row560) (joinSpan row561 row562))) (joinSpan (joinSpan (joinSpan row563 row564) (joinSpan row565 row566)) (joinSpan (joinSpan row567 row568) (joinSpan row569 row570)))))

end Obligations.Audit.BookEarlySale
