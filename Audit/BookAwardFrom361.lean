import Audit.BookAwardRange
namespace Obligations.Audit.BookEarlySale
open Surety BookFill BookFill.ChargeTests ClaimTransfer
set_option maxRecDepth 12288
set_option maxHeartbeats 8000000

private theorem row361 : span allCredits 361 362 := singleCredit 361 rfl

private theorem row362 : span allCredits 362 363 := singleCredit 362 rfl

private theorem row363 : span allCredits 363 364 := singleCredit 363 rfl

private theorem row364 : span allCredits 364 365 := singleCredit 364 rfl

private theorem row365 : span allCredits 365 366 := singleCredit 365 rfl

private theorem row366 : span allCredits 366 367 := singleCredit 366 rfl

private theorem row367 : span allCredits 367 368 := singleCredit 367 rfl

private theorem row368 : span allCredits 368 369 := singleCredit 368 rfl

private theorem row369 : span allCredits 369 370 := singleCredit 369 rfl

private theorem row370 : span allCredits 370 371 := singleCredit 370 rfl

private theorem row371 : span allCredits 371 372 := singleCredit 371 rfl

private theorem row372 : span allCredits 372 373 := singleCredit 372 rfl

private theorem row373 : span allCredits 373 374 := singleCredit 373 rfl

private theorem row374 : span allCredits 374 375 := singleCredit 374 rfl

private theorem row375 : span allCredits 375 376 := singleCredit 375 rfl

private theorem row376 : span allCredits 376 377 := singleCredit 376 rfl

private theorem row377 : span allCredits 377 378 := singleCredit 377 rfl

private theorem row378 : span allCredits 378 379 := singleCredit 378 rfl

private theorem row379 : span allCredits 379 380 := singleCredit 379 rfl

private theorem row380 : span allCredits 380 381 := singleCredit 380 rfl

private theorem row381 : span allCredits 381 382 := singleCredit 381 rfl

private theorem row382 : span allCredits 382 383 := singleCredit 382 rfl

private theorem row383 : span allCredits 383 384 := singleCredit 383 rfl

private theorem row384 : span allCredits 384 385 := singleCredit 384 rfl

private theorem row385 : span allCredits 385 386 := singleCredit 385 rfl

private theorem row386 : span allCredits 386 387 := singleCredit 386 rfl

private theorem row387 : span allCredits 387 388 := singleCredit 387 rfl

private theorem row388 : span allCredits 388 389 := singleCredit 388 rfl

private theorem row389 : span allCredits 389 390 := singleCredit 389 rfl

private theorem row390 : span allCredits 390 391 := singleCredit 390 rfl

theorem awardsFrom361 : span allCredits 361 391 :=
  (joinSpan (joinSpan (joinSpan (joinSpan row361 (joinSpan row362 row363)) (joinSpan (joinSpan row364 row365) (joinSpan row366 row367))) (joinSpan (joinSpan (joinSpan row368 row369) (joinSpan row370 row371)) (joinSpan (joinSpan row372 row373) (joinSpan row374 row375)))) (joinSpan (joinSpan (joinSpan row376 (joinSpan row377 row378)) (joinSpan (joinSpan row379 row380) (joinSpan row381 row382))) (joinSpan (joinSpan (joinSpan row383 row384) (joinSpan row385 row386)) (joinSpan (joinSpan row387 row388) (joinSpan row389 row390)))))

end Obligations.Audit.BookEarlySale
