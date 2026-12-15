import Audit.BookAwardRange
namespace Obligations.Audit.BookEarlySale
open Surety BookFill BookFill.ChargeTests ClaimTransfer
set_option maxRecDepth 12288
set_option maxHeartbeats 8000000

private theorem row331 : span allCredits 331 332 := singleCredit 331 rfl

private theorem row332 : span allCredits 332 333 := singleCredit 332 rfl

private theorem row333 : span allCredits 333 334 := singleCredit 333 rfl

private theorem row334 : span allCredits 334 335 := singleCredit 334 rfl

private theorem row335 : span allCredits 335 336 := singleCredit 335 rfl

private theorem row336 : span allCredits 336 337 := singleCredit 336 rfl

private theorem row337 : span allCredits 337 338 := singleCredit 337 rfl

private theorem row338 : span allCredits 338 339 := singleCredit 338 rfl

private theorem row339 : span allCredits 339 340 := singleCredit 339 rfl

private theorem row340 : span allCredits 340 341 := singleCredit 340 rfl

private theorem row341 : span allCredits 341 342 := singleCredit 341 rfl

private theorem row342 : span allCredits 342 343 := singleCredit 342 rfl

private theorem row343 : span allCredits 343 344 := singleCredit 343 rfl

private theorem row344 : span allCredits 344 345 := singleCredit 344 rfl

private theorem row345 : span allCredits 345 346 := singleCredit 345 rfl

private theorem row346 : span allCredits 346 347 := singleCredit 346 rfl

private theorem row347 : span allCredits 347 348 := singleCredit 347 rfl

private theorem row348 : span allCredits 348 349 := singleCredit 348 rfl

private theorem row349 : span allCredits 349 350 := singleCredit 349 rfl

private theorem row350 : span allCredits 350 351 := singleCredit 350 rfl

private theorem row351 : span allCredits 351 352 := singleCredit 351 rfl

private theorem row352 : span allCredits 352 353 := singleCredit 352 rfl

private theorem row353 : span allCredits 353 354 := singleCredit 353 rfl

private theorem row354 : span allCredits 354 355 := singleCredit 354 rfl

private theorem row355 : span allCredits 355 356 := singleCredit 355 rfl

private theorem row356 : span allCredits 356 357 := singleCredit 356 rfl

private theorem row357 : span allCredits 357 358 := singleCredit 357 rfl

private theorem row358 : span allCredits 358 359 := singleCredit 358 rfl

private theorem row359 : span allCredits 359 360 := singleCredit 359 rfl

private theorem row360 : span allCredits 360 361 := singleCredit 360 rfl

theorem awardsFrom331 : span allCredits 331 361 :=
  (joinSpan (joinSpan (joinSpan (joinSpan row331 (joinSpan row332 row333)) (joinSpan (joinSpan row334 row335) (joinSpan row336 row337))) (joinSpan (joinSpan (joinSpan row338 row339) (joinSpan row340 row341)) (joinSpan (joinSpan row342 row343) (joinSpan row344 row345)))) (joinSpan (joinSpan (joinSpan row346 (joinSpan row347 row348)) (joinSpan (joinSpan row349 row350) (joinSpan row351 row352))) (joinSpan (joinSpan (joinSpan row353 row354) (joinSpan row355 row356)) (joinSpan (joinSpan row357 row358) (joinSpan row359 row360)))))

end Obligations.Audit.BookEarlySale
