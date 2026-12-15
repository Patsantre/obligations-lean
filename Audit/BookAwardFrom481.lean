import Audit.BookAwardRange
namespace Obligations.Audit.BookEarlySale
open Surety BookFill BookFill.ChargeTests ClaimTransfer
set_option maxRecDepth 12288
set_option maxHeartbeats 8000000

private theorem row481 : span allCredits 481 482 := singleCredit 481 rfl

private theorem row482 : span allCredits 482 483 := singleCredit 482 rfl

private theorem row483 : span allCredits 483 484 := singleCredit 483 rfl

private theorem row484 : span allCredits 484 485 := singleCredit 484 rfl

private theorem row485 : span allCredits 485 486 := singleCredit 485 rfl

private theorem row486 : span allCredits 486 487 := singleCredit 486 rfl

private theorem row487 : span allCredits 487 488 := singleCredit 487 rfl

private theorem row488 : span allCredits 488 489 := singleCredit 488 rfl

private theorem row489 : span allCredits 489 490 := singleCredit 489 rfl

private theorem row490 : span allCredits 490 491 := singleCredit 490 rfl

private theorem row491 : span allCredits 491 492 := singleCredit 491 rfl

private theorem row492 : span allCredits 492 493 := singleCredit 492 rfl

private theorem row493 : span allCredits 493 494 := singleCredit 493 rfl

private theorem row494 : span allCredits 494 495 := singleCredit 494 rfl

private theorem row495 : span allCredits 495 496 := singleCredit 495 rfl

private theorem row496 : span allCredits 496 497 := singleCredit 496 rfl

private theorem row497 : span allCredits 497 498 := singleCredit 497 rfl

private theorem row498 : span allCredits 498 499 := singleCredit 498 rfl

private theorem row499 : span allCredits 499 500 := singleCredit 499 rfl

private theorem row500 : span allCredits 500 501 := singleCredit 500 rfl

private theorem row501 : span allCredits 501 502 := singleCredit 501 rfl

private theorem row502 : span allCredits 502 503 := singleCredit 502 rfl

private theorem row503 : span allCredits 503 504 := singleCredit 503 rfl

private theorem row504 : span allCredits 504 505 := singleCredit 504 rfl

private theorem row505 : span allCredits 505 506 := singleCredit 505 rfl

private theorem row506 : span allCredits 506 507 := singleCredit 506 rfl

private theorem row507 : span allCredits 507 508 := singleCredit 507 rfl

private theorem row508 : span allCredits 508 509 := singleCredit 508 rfl

private theorem row509 : span allCredits 509 510 := singleCredit 509 rfl

private theorem row510 : span allCredits 510 511 := singleCredit 510 rfl

theorem awardsFrom481 : span allCredits 481 511 :=
  (joinSpan (joinSpan (joinSpan (joinSpan row481 (joinSpan row482 row483)) (joinSpan (joinSpan row484 row485) (joinSpan row486 row487))) (joinSpan (joinSpan (joinSpan row488 row489) (joinSpan row490 row491)) (joinSpan (joinSpan row492 row493) (joinSpan row494 row495)))) (joinSpan (joinSpan (joinSpan row496 (joinSpan row497 row498)) (joinSpan (joinSpan row499 row500) (joinSpan row501 row502))) (joinSpan (joinSpan (joinSpan row503 row504) (joinSpan row505 row506)) (joinSpan (joinSpan row507 row508) (joinSpan row509 row510)))))

end Obligations.Audit.BookEarlySale
