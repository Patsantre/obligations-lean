import Audit.BookAwardRange
namespace Obligations.Audit.BookEarlySale
open Surety BookFill BookFill.ChargeTests ClaimTransfer
set_option maxRecDepth 12288
set_option maxHeartbeats 8000000

private theorem row421 : span allCredits 421 422 := singleCredit 421 rfl

private theorem row422 : span allCredits 422 423 := singleCredit 422 rfl

private theorem row423 : span allCredits 423 424 := singleCredit 423 rfl

private theorem row424 : span allCredits 424 425 := singleCredit 424 rfl

private theorem row425 : span allCredits 425 426 := singleCredit 425 rfl

private theorem row426 : span allCredits 426 427 := singleCredit 426 rfl

private theorem row427 : span allCredits 427 428 := singleCredit 427 rfl

private theorem row428 : span allCredits 428 429 := singleCredit 428 rfl

private theorem row429 : span allCredits 429 430 := singleCredit 429 rfl

private theorem row430 : span allCredits 430 431 := singleCredit 430 rfl

private theorem row431 : span allCredits 431 432 := singleCredit 431 rfl

private theorem row432 : span allCredits 432 433 := singleCredit 432 rfl

private theorem row433 : span allCredits 433 434 := singleCredit 433 rfl

private theorem row434 : span allCredits 434 435 := singleCredit 434 rfl

private theorem row435 : span allCredits 435 436 := singleCredit 435 rfl

private theorem row436 : span allCredits 436 437 := singleCredit 436 rfl

private theorem row437 : span allCredits 437 438 := singleCredit 437 rfl

private theorem row438 : span allCredits 438 439 := singleCredit 438 rfl

private theorem row439 : span allCredits 439 440 := singleCredit 439 rfl

private theorem row440 : span allCredits 440 441 := singleCredit 440 rfl

private theorem row441 : span allCredits 441 442 := singleCredit 441 rfl

private theorem row442 : span allCredits 442 443 := singleCredit 442 rfl

private theorem row443 : span allCredits 443 444 := singleCredit 443 rfl

private theorem row444 : span allCredits 444 445 := singleCredit 444 rfl

private theorem row445 : span allCredits 445 446 := singleCredit 445 rfl

private theorem row446 : span allCredits 446 447 := singleCredit 446 rfl

private theorem row447 : span allCredits 447 448 := singleCredit 447 rfl

private theorem row448 : span allCredits 448 449 := singleCredit 448 rfl

private theorem row449 : span allCredits 449 450 := singleCredit 449 rfl

private theorem row450 : span allCredits 450 451 := singleCredit 450 rfl

theorem awardsFrom421 : span allCredits 421 451 :=
  (joinSpan (joinSpan (joinSpan (joinSpan row421 (joinSpan row422 row423)) (joinSpan (joinSpan row424 row425) (joinSpan row426 row427))) (joinSpan (joinSpan (joinSpan row428 row429) (joinSpan row430 row431)) (joinSpan (joinSpan row432 row433) (joinSpan row434 row435)))) (joinSpan (joinSpan (joinSpan row436 (joinSpan row437 row438)) (joinSpan (joinSpan row439 row440) (joinSpan row441 row442))) (joinSpan (joinSpan (joinSpan row443 row444) (joinSpan row445 row446)) (joinSpan (joinSpan row447 row448) (joinSpan row449 row450)))))

end Obligations.Audit.BookEarlySale
