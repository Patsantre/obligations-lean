import Audit.BookAwardRange
namespace Obligations.Audit.BookEarlySale
open Surety BookFill BookFill.ChargeTests ClaimTransfer
set_option maxRecDepth 12288
set_option maxHeartbeats 8000000

private theorem row511 : span allCredits 511 512 := singleCredit 511 rfl

private theorem row512 : span allCredits 512 513 := singleCredit 512 rfl

private theorem row513 : span allCredits 513 514 := singleCredit 513 rfl

private theorem row514 : span allCredits 514 515 := singleCredit 514 rfl

private theorem row515 : span allCredits 515 516 := singleCredit 515 rfl

private theorem row516 : span allCredits 516 517 := singleCredit 516 rfl

private theorem row517 : span allCredits 517 518 := singleCredit 517 rfl

private theorem row518 : span allCredits 518 519 := singleCredit 518 rfl

private theorem row519 : span allCredits 519 520 := singleCredit 519 rfl

private theorem row520 : span allCredits 520 521 := singleCredit 520 rfl

private theorem row521 : span allCredits 521 522 := singleCredit 521 rfl

private theorem row522 : span allCredits 522 523 := singleCredit 522 rfl

private theorem row523 : span allCredits 523 524 := singleCredit 523 rfl

private theorem row524 : span allCredits 524 525 := singleCredit 524 rfl

private theorem row525 : span allCredits 525 526 := singleCredit 525 rfl

private theorem row526 : span allCredits 526 527 := singleCredit 526 rfl

private theorem row527 : span allCredits 527 528 := singleCredit 527 rfl

private theorem row528 : span allCredits 528 529 := singleCredit 528 rfl

private theorem row529 : span allCredits 529 530 := singleCredit 529 rfl

private theorem row530 : span allCredits 530 531 := singleCredit 530 rfl

private theorem row531 : span allCredits 531 532 := singleCredit 531 rfl

private theorem row532 : span allCredits 532 533 := singleCredit 532 rfl

private theorem row533 : span allCredits 533 534 := singleCredit 533 rfl

private theorem row534 : span allCredits 534 535 := singleCredit 534 rfl

private theorem row535 : span allCredits 535 536 := singleCredit 535 rfl

private theorem row536 : span allCredits 536 537 := singleCredit 536 rfl

private theorem row537 : span allCredits 537 538 := singleCredit 537 rfl

private theorem row538 : span allCredits 538 539 := singleCredit 538 rfl

private theorem row539 : span allCredits 539 540 := singleCredit 539 rfl

private theorem row540 : span allCredits 540 541 := singleCredit 540 rfl

theorem awardsFrom511 : span allCredits 511 541 :=
  (joinSpan (joinSpan (joinSpan (joinSpan row511 (joinSpan row512 row513)) (joinSpan (joinSpan row514 row515) (joinSpan row516 row517))) (joinSpan (joinSpan (joinSpan row518 row519) (joinSpan row520 row521)) (joinSpan (joinSpan row522 row523) (joinSpan row524 row525)))) (joinSpan (joinSpan (joinSpan row526 (joinSpan row527 row528)) (joinSpan (joinSpan row529 row530) (joinSpan row531 row532))) (joinSpan (joinSpan (joinSpan row533 row534) (joinSpan row535 row536)) (joinSpan (joinSpan row537 row538) (joinSpan row539 row540)))))

end Obligations.Audit.BookEarlySale
