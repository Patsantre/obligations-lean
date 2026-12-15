import Audit.BookSellerCases
namespace Obligations.Audit.BookSeller
open Surety BookFill BookFill.ChargeTests ClaimTransfer Warranty BookEarlySale
set_option maxRecDepth 12288
set_option maxHeartbeats 8000000

private theorem row226 : span checkSale 226 231 := checkedSpan checkSale 226 5 rfl

private theorem row231 : span checkSale 231 236 := checkedSpan checkSale 231 5 rfl

private theorem row236 : span checkSale 236 241 := checkedSpan checkSale 236 5 rfl

private theorem row241 : span checkSale 241 246 := checkedSpan checkSale 241 5 rfl

private theorem row246 : span checkSale 246 251 := checkedSpan checkSale 246 5 rfl

private theorem row251 : span checkSale 251 256 := checkedSpan checkSale 251 5 rfl

private theorem row256 : span checkSale 256 261 := checkedSpan checkSale 256 5 rfl

private theorem row261 : span checkSale 261 266 := checkedSpan checkSale 261 5 rfl

private theorem row266 : span checkSale 266 271 := checkedSpan checkSale 266 5 rfl

private theorem row271 : span checkSale 271 276 := checkedSpan checkSale 271 5 rfl

private theorem row276 : span checkSale 276 281 := checkedSpan checkSale 276 5 rfl

private theorem row281 : span checkSale 281 286 := checkedSpan checkSale 281 5 rfl

private theorem row286 : span checkSale 286 291 := checkedSpan checkSale 286 5 rfl

private theorem row291 : span checkSale 291 296 := checkedSpan checkSale 291 5 rfl

private theorem row296 : span checkSale 296 301 := checkedSpan checkSale 296 5 rfl

theorem checkedFrom226 : span checkSale 226 301 :=
  (joinSpan (joinSpan (joinSpan row226 (joinSpan row231 row236)) (joinSpan (joinSpan row241 row246) (joinSpan row251 row256))) (joinSpan (joinSpan (joinSpan row261 row266) (joinSpan row271 row276)) (joinSpan (joinSpan row281 row286) (joinSpan row291 row296))))

end Obligations.Audit.BookSeller
