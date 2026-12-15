import Audit.BookSellerCases
namespace Obligations.Audit.BookSeller
open Surety BookFill BookFill.ChargeTests ClaimTransfer Warranty BookEarlySale
set_option maxRecDepth 12288
set_option maxHeartbeats 8000000

private theorem row301 : span checkSale 301 306 := checkedSpan checkSale 301 5 rfl

private theorem row306 : span checkSale 306 311 := checkedSpan checkSale 306 5 rfl

private theorem row311 : span checkSale 311 316 := checkedSpan checkSale 311 5 rfl

private theorem row316 : span checkSale 316 321 := checkedSpan checkSale 316 5 rfl

private theorem row321 : span checkSale 321 326 := checkedSpan checkSale 321 5 rfl

private theorem row326 : span checkSale 326 331 := checkedSpan checkSale 326 5 rfl

private theorem row331 : span checkSale 331 336 := checkedSpan checkSale 331 5 rfl

private theorem row336 : span checkSale 336 341 := checkedSpan checkSale 336 5 rfl

private theorem row341 : span checkSale 341 346 := checkedSpan checkSale 341 5 rfl

private theorem row346 : span checkSale 346 351 := checkedSpan checkSale 346 5 rfl

private theorem row351 : span checkSale 351 356 := checkedSpan checkSale 351 5 rfl

private theorem row356 : span checkSale 356 361 := checkedSpan checkSale 356 5 rfl

private theorem row361 : span checkSale 361 366 := checkedSpan checkSale 361 5 rfl

private theorem row366 : span checkSale 366 371 := checkedSpan checkSale 366 5 rfl

private theorem row371 : span checkSale 371 376 := checkedSpan checkSale 371 5 rfl

theorem checkedFrom301 : span checkSale 301 376 :=
  (joinSpan (joinSpan (joinSpan row301 (joinSpan row306 row311)) (joinSpan (joinSpan row316 row321) (joinSpan row326 row331))) (joinSpan (joinSpan (joinSpan row336 row341) (joinSpan row346 row351)) (joinSpan (joinSpan row356 row361) (joinSpan row366 row371))))

end Obligations.Audit.BookSeller
