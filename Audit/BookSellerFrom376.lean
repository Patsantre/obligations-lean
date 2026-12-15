import Audit.BookSellerCases
namespace Obligations.Audit.BookSeller
open Surety BookFill BookFill.ChargeTests ClaimTransfer Warranty BookEarlySale
set_option maxRecDepth 12288
set_option maxHeartbeats 8000000

private theorem row376 : span checkSale 376 381 := checkedSpan checkSale 376 5 rfl

private theorem row381 : span checkSale 381 386 := checkedSpan checkSale 381 5 rfl

private theorem row386 : span checkSale 386 391 := checkedSpan checkSale 386 5 rfl

private theorem row391 : span checkSale 391 396 := checkedSpan checkSale 391 5 rfl

private theorem row396 : span checkSale 396 401 := checkedSpan checkSale 396 5 rfl

private theorem row401 : span checkSale 401 406 := checkedSpan checkSale 401 5 rfl

private theorem row406 : span checkSale 406 411 := checkedSpan checkSale 406 5 rfl

private theorem row411 : span checkSale 411 416 := checkedSpan checkSale 411 5 rfl

private theorem row416 : span checkSale 416 421 := checkedSpan checkSale 416 5 rfl

private theorem row421 : span checkSale 421 426 := checkedSpan checkSale 421 5 rfl

private theorem row426 : span checkSale 426 431 := checkedSpan checkSale 426 5 rfl

private theorem row431 : span checkSale 431 436 := checkedSpan checkSale 431 5 rfl

private theorem row436 : span checkSale 436 441 := checkedSpan checkSale 436 5 rfl

private theorem row441 : span checkSale 441 446 := checkedSpan checkSale 441 5 rfl

private theorem row446 : span checkSale 446 451 := checkedSpan checkSale 446 5 rfl

theorem checkedFrom376 : span checkSale 376 451 :=
  (joinSpan (joinSpan (joinSpan row376 (joinSpan row381 row386)) (joinSpan (joinSpan row391 row396) (joinSpan row401 row406))) (joinSpan (joinSpan (joinSpan row411 row416) (joinSpan row421 row426)) (joinSpan (joinSpan row431 row436) (joinSpan row441 row446))))

end Obligations.Audit.BookSeller
