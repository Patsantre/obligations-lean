import Audit.BookAwardRange
namespace Obligations.Audit.BookEarlySale
open Surety BookFill BookFill.ChargeTests ClaimTransfer
set_option maxRecDepth 12288
set_option maxHeartbeats 8000000

private theorem row451 : span allCredits 451 452 := singleCredit 451 rfl

private theorem row452 : span allCredits 452 453 := singleCredit 452 rfl

private theorem row453 : span allCredits 453 454 := singleCredit 453 rfl

private theorem row454 : span allCredits 454 455 := singleCredit 454 rfl

private theorem row455 : span allCredits 455 456 := singleCredit 455 rfl

private theorem row456 : span allCredits 456 457 := singleCredit 456 rfl

private theorem row457 : span allCredits 457 458 := singleCredit 457 rfl

private theorem row458 : span allCredits 458 459 := singleCredit 458 rfl

private theorem row459 : span allCredits 459 460 := singleCredit 459 rfl

private theorem row460 : span allCredits 460 461 := singleCredit 460 rfl

private theorem row461 : span allCredits 461 462 := singleCredit 461 rfl

private theorem row462 : span allCredits 462 463 := singleCredit 462 rfl

private theorem row463 : span allCredits 463 464 := singleCredit 463 rfl

private theorem row464 : span allCredits 464 465 := singleCredit 464 rfl

private theorem row465 : span allCredits 465 466 := singleCredit 465 rfl

private theorem row466 : span allCredits 466 467 := singleCredit 466 rfl

private theorem row467 : span allCredits 467 468 := singleCredit 467 rfl

private theorem row468 : span allCredits 468 469 := singleCredit 468 rfl

private theorem row469 : span allCredits 469 470 := singleCredit 469 rfl

private theorem row470 : span allCredits 470 471 := singleCredit 470 rfl

private theorem row471 : span allCredits 471 472 := singleCredit 471 rfl

private theorem row472 : span allCredits 472 473 := singleCredit 472 rfl

private theorem row473 : span allCredits 473 474 := singleCredit 473 rfl

private theorem row474 : span allCredits 474 475 := singleCredit 474 rfl

private theorem row475 : span allCredits 475 476 := singleCredit 475 rfl

private theorem row476 : span allCredits 476 477 := singleCredit 476 rfl

private theorem row477 : span allCredits 477 478 := singleCredit 477 rfl

private theorem row478 : span allCredits 478 479 := singleCredit 478 rfl

private theorem row479 : span allCredits 479 480 := singleCredit 479 rfl

private theorem row480 : span allCredits 480 481 := singleCredit 480 rfl

theorem awardsFrom451 : span allCredits 451 481 :=
  (joinSpan (joinSpan (joinSpan (joinSpan row451 (joinSpan row452 row453)) (joinSpan (joinSpan row454 row455) (joinSpan row456 row457))) (joinSpan (joinSpan (joinSpan row458 row459) (joinSpan row460 row461)) (joinSpan (joinSpan row462 row463) (joinSpan row464 row465)))) (joinSpan (joinSpan (joinSpan row466 (joinSpan row467 row468)) (joinSpan (joinSpan row469 row470) (joinSpan row471 row472))) (joinSpan (joinSpan (joinSpan row473 row474) (joinSpan row475 row476)) (joinSpan (joinSpan row477 row478) (joinSpan row479 row480)))))

end Obligations.Audit.BookEarlySale
