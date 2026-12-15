import Audit.BookSellerCases
namespace Obligations.Audit.BookSeller
open Surety BookFill BookFill.ChargeTests ClaimTransfer Warranty BookEarlySale
set_option maxRecDepth 12288
set_option maxHeartbeats 8000000

private theorem row451 : span checkSale 451 456 := checkedSpan checkSale 451 5 rfl

private theorem row456 : span checkSale 456 461 := checkedSpan checkSale 456 5 rfl

private theorem row461 : span checkSale 461 466 := checkedSpan checkSale 461 5 rfl

private theorem row466 : span checkSale 466 471 := checkedSpan checkSale 466 5 rfl

private theorem row471 : span checkSale 471 476 := checkedSpan checkSale 471 5 rfl

private theorem row476 : span checkSale 476 481 := checkedSpan checkSale 476 5 rfl

private theorem row481 : span checkSale 481 486 := checkedSpan checkSale 481 5 rfl

private theorem row486 : span checkSale 486 491 := checkedSpan checkSale 486 5 rfl

private theorem row491 : span checkSale 491 496 := checkedSpan checkSale 491 5 rfl

private theorem row496 : span checkSale 496 501 := checkedSpan checkSale 496 5 rfl

private theorem row501 : span checkSale 501 506 := checkedSpan checkSale 501 5 rfl

private theorem row506 : span checkSale 506 511 := checkedSpan checkSale 506 5 rfl

private theorem row511 : span checkSale 511 516 := checkedSpan checkSale 511 5 rfl

private theorem row516 : span checkSale 516 521 := checkedSpan checkSale 516 5 rfl

private theorem row521 : span checkSale 521 526 := checkedSpan checkSale 521 5 rfl

theorem checkedFrom451 : span checkSale 451 526 :=
  (joinSpan (joinSpan (joinSpan row451 (joinSpan row456 row461)) (joinSpan (joinSpan row466 row471) (joinSpan row476 row481))) (joinSpan (joinSpan (joinSpan row486 row491) (joinSpan row496 row501)) (joinSpan (joinSpan row506 row511) (joinSpan row516 row521))))

end Obligations.Audit.BookSeller
