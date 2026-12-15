import Audit.BookAwardRange
namespace Obligations.Audit.BookEarlySale
open Surety BookFill BookFill.ChargeTests ClaimTransfer
set_option maxRecDepth 12288
set_option maxHeartbeats 8000000

private theorem row301 : span allCredits 301 302 := singleCredit 301 rfl

private theorem row302 : span allCredits 302 303 := singleCredit 302 rfl

private theorem row303 : span allCredits 303 304 := singleCredit 303 rfl

private theorem row304 : span allCredits 304 305 := singleCredit 304 rfl

private theorem row305 : span allCredits 305 306 := singleCredit 305 rfl

private theorem row306 : span allCredits 306 307 := singleCredit 306 rfl

private theorem row307 : span allCredits 307 308 := singleCredit 307 rfl

private theorem row308 : span allCredits 308 309 := singleCredit 308 rfl

private theorem row309 : span allCredits 309 310 := singleCredit 309 rfl

private theorem row310 : span allCredits 310 311 := singleCredit 310 rfl

private theorem row311 : span allCredits 311 312 := singleCredit 311 rfl

private theorem row312 : span allCredits 312 313 := singleCredit 312 rfl

private theorem row313 : span allCredits 313 314 := singleCredit 313 rfl

private theorem row314 : span allCredits 314 315 := singleCredit 314 rfl

private theorem row315 : span allCredits 315 316 := singleCredit 315 rfl

private theorem row316 : span allCredits 316 317 := singleCredit 316 rfl

private theorem row317 : span allCredits 317 318 := singleCredit 317 rfl

private theorem row318 : span allCredits 318 319 := singleCredit 318 rfl

private theorem row319 : span allCredits 319 320 := singleCredit 319 rfl

private theorem row320 : span allCredits 320 321 := singleCredit 320 rfl

private theorem row321 : span allCredits 321 322 := singleCredit 321 rfl

private theorem row322 : span allCredits 322 323 := singleCredit 322 rfl

private theorem row323 : span allCredits 323 324 := singleCredit 323 rfl

private theorem row324 : span allCredits 324 325 := singleCredit 324 rfl

private theorem row325 : span allCredits 325 326 := singleCredit 325 rfl

private theorem row326 : span allCredits 326 327 := singleCredit 326 rfl

private theorem row327 : span allCredits 327 328 := singleCredit 327 rfl

private theorem row328 : span allCredits 328 329 := singleCredit 328 rfl

private theorem row329 : span allCredits 329 330 := singleCredit 329 rfl

private theorem row330 : span allCredits 330 331 := singleCredit 330 rfl

theorem awardsFrom301 : span allCredits 301 331 :=
  (joinSpan (joinSpan (joinSpan (joinSpan row301 (joinSpan row302 row303)) (joinSpan (joinSpan row304 row305) (joinSpan row306 row307))) (joinSpan (joinSpan (joinSpan row308 row309) (joinSpan row310 row311)) (joinSpan (joinSpan row312 row313) (joinSpan row314 row315)))) (joinSpan (joinSpan (joinSpan row316 (joinSpan row317 row318)) (joinSpan (joinSpan row319 row320) (joinSpan row321 row322))) (joinSpan (joinSpan (joinSpan row323 row324) (joinSpan row325 row326)) (joinSpan (joinSpan row327 row328) (joinSpan row329 row330)))))

end Obligations.Audit.BookEarlySale
