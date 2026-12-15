import Audit.BookSellerCases
namespace Obligations.Audit.BookSeller
open Surety BookFill BookFill.ChargeTests ClaimTransfer Warranty BookEarlySale
set_option maxRecDepth 12288
set_option maxHeartbeats 8000000

private theorem row526 : span checkSale 526 531 := checkedSpan checkSale 526 5 rfl

private theorem row531 : span checkSale 531 536 := checkedSpan checkSale 531 5 rfl

private theorem row536 : span checkSale 536 541 := checkedSpan checkSale 536 5 rfl

private theorem row541 : span checkSale 541 546 := checkedSpan checkSale 541 5 rfl

private theorem row546 : span checkSale 546 551 := checkedSpan checkSale 546 5 rfl

private theorem row551 : span checkSale 551 556 := checkedSpan checkSale 551 5 rfl

private theorem row556 : span checkSale 556 561 := checkedSpan checkSale 556 5 rfl

private theorem row561 : span checkSale 561 566 := checkedSpan checkSale 561 5 rfl

private theorem row566 : span checkSale 566 571 := checkedSpan checkSale 566 5 rfl

private theorem row571 : span checkSale 571 576 := checkedSpan checkSale 571 5 rfl

private theorem row576 : span checkSale 576 581 := checkedSpan checkSale 576 5 rfl

private theorem row581 : span checkSale 581 586 := checkedSpan checkSale 581 5 rfl

private theorem row586 : span checkSale 586 591 := checkedSpan checkSale 586 5 rfl

private theorem row591 : span checkSale 591 596 := checkedSpan checkSale 591 5 rfl

private theorem row596 : span checkSale 596 601 := checkedSpan checkSale 596 5 rfl

theorem checkedFrom526 : span checkSale 526 601 :=
  (joinSpan (joinSpan (joinSpan row526 (joinSpan row531 row536)) (joinSpan (joinSpan row541 row546) (joinSpan row551 row556))) (joinSpan (joinSpan (joinSpan row561 row566) (joinSpan row571 row576)) (joinSpan (joinSpan row581 row586) (joinSpan row591 row596))))

end Obligations.Audit.BookSeller
