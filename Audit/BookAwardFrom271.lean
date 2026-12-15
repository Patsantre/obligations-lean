import Audit.BookAwardRange
namespace Obligations.Audit.BookEarlySale
open Surety BookFill BookFill.ChargeTests ClaimTransfer
set_option maxRecDepth 12288
set_option maxHeartbeats 8000000

private theorem row271 : span allCredits 271 272 := singleCredit 271 rfl

private theorem row272 : span allCredits 272 273 := singleCredit 272 rfl

private theorem row273 : span allCredits 273 274 := singleCredit 273 rfl

private theorem row274 : span allCredits 274 275 := singleCredit 274 rfl

private theorem row275 : span allCredits 275 276 := singleCredit 275 rfl

private theorem row276 : span allCredits 276 277 := singleCredit 276 rfl

private theorem row277 : span allCredits 277 278 := singleCredit 277 rfl

private theorem row278 : span allCredits 278 279 := singleCredit 278 rfl

private theorem row279 : span allCredits 279 280 := singleCredit 279 rfl

private theorem row280 : span allCredits 280 281 := singleCredit 280 rfl

private theorem row281 : span allCredits 281 282 := singleCredit 281 rfl

private theorem row282 : span allCredits 282 283 := singleCredit 282 rfl

private theorem row283 : span allCredits 283 284 := singleCredit 283 rfl

private theorem row284 : span allCredits 284 285 := singleCredit 284 rfl

private theorem row285 : span allCredits 285 286 := singleCredit 285 rfl

private theorem row286 : span allCredits 286 287 := singleCredit 286 rfl

private theorem row287 : span allCredits 287 288 := singleCredit 287 rfl

private theorem row288 : span allCredits 288 289 := singleCredit 288 rfl

private theorem row289 : span allCredits 289 290 := singleCredit 289 rfl

private theorem row290 : span allCredits 290 291 := singleCredit 290 rfl

private theorem row291 : span allCredits 291 292 := singleCredit 291 rfl

private theorem row292 : span allCredits 292 293 := singleCredit 292 rfl

private theorem row293 : span allCredits 293 294 := singleCredit 293 rfl

private theorem row294 : span allCredits 294 295 := singleCredit 294 rfl

private theorem row295 : span allCredits 295 296 := singleCredit 295 rfl

private theorem row296 : span allCredits 296 297 := singleCredit 296 rfl

private theorem row297 : span allCredits 297 298 := singleCredit 297 rfl

private theorem row298 : span allCredits 298 299 := singleCredit 298 rfl

private theorem row299 : span allCredits 299 300 := singleCredit 299 rfl

private theorem row300 : span allCredits 300 301 := singleCredit 300 rfl

theorem awardsFrom271 : span allCredits 271 301 :=
  (joinSpan (joinSpan (joinSpan (joinSpan row271 (joinSpan row272 row273)) (joinSpan (joinSpan row274 row275) (joinSpan row276 row277))) (joinSpan (joinSpan (joinSpan row278 row279) (joinSpan row280 row281)) (joinSpan (joinSpan row282 row283) (joinSpan row284 row285)))) (joinSpan (joinSpan (joinSpan row286 (joinSpan row287 row288)) (joinSpan (joinSpan row289 row290) (joinSpan row291 row292))) (joinSpan (joinSpan (joinSpan row293 row294) (joinSpan row295 row296)) (joinSpan (joinSpan row297 row298) (joinSpan row299 row300)))))

end Obligations.Audit.BookEarlySale
