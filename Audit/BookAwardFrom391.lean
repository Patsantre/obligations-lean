import Audit.BookAwardRange
namespace Obligations.Audit.BookEarlySale
open Surety BookFill BookFill.ChargeTests ClaimTransfer
set_option maxRecDepth 12288
set_option maxHeartbeats 8000000

private theorem row391 : span allCredits 391 392 := singleCredit 391 rfl

private theorem row392 : span allCredits 392 393 := singleCredit 392 rfl

private theorem row393 : span allCredits 393 394 := singleCredit 393 rfl

private theorem row394 : span allCredits 394 395 := singleCredit 394 rfl

private theorem row395 : span allCredits 395 396 := singleCredit 395 rfl

private theorem row396 : span allCredits 396 397 := singleCredit 396 rfl

private theorem row397 : span allCredits 397 398 := singleCredit 397 rfl

private theorem row398 : span allCredits 398 399 := singleCredit 398 rfl

private theorem row399 : span allCredits 399 400 := singleCredit 399 rfl

private theorem row400 : span allCredits 400 401 := singleCredit 400 rfl

private theorem row401 : span allCredits 401 402 := singleCredit 401 rfl

private theorem row402 : span allCredits 402 403 := singleCredit 402 rfl

private theorem row403 : span allCredits 403 404 := singleCredit 403 rfl

private theorem row404 : span allCredits 404 405 := singleCredit 404 rfl

private theorem row405 : span allCredits 405 406 := singleCredit 405 rfl

private theorem row406 : span allCredits 406 407 := singleCredit 406 rfl

private theorem row407 : span allCredits 407 408 := singleCredit 407 rfl

private theorem row408 : span allCredits 408 409 := singleCredit 408 rfl

private theorem row409 : span allCredits 409 410 := singleCredit 409 rfl

private theorem row410 : span allCredits 410 411 := singleCredit 410 rfl

private theorem row411 : span allCredits 411 412 := singleCredit 411 rfl

private theorem row412 : span allCredits 412 413 := singleCredit 412 rfl

private theorem row413 : span allCredits 413 414 := singleCredit 413 rfl

private theorem row414 : span allCredits 414 415 := singleCredit 414 rfl

private theorem row415 : span allCredits 415 416 := singleCredit 415 rfl

private theorem row416 : span allCredits 416 417 := singleCredit 416 rfl

private theorem row417 : span allCredits 417 418 := singleCredit 417 rfl

private theorem row418 : span allCredits 418 419 := singleCredit 418 rfl

private theorem row419 : span allCredits 419 420 := singleCredit 419 rfl

private theorem row420 : span allCredits 420 421 := singleCredit 420 rfl

theorem awardsFrom391 : span allCredits 391 421 :=
  (joinSpan (joinSpan (joinSpan (joinSpan row391 (joinSpan row392 row393)) (joinSpan (joinSpan row394 row395) (joinSpan row396 row397))) (joinSpan (joinSpan (joinSpan row398 row399) (joinSpan row400 row401)) (joinSpan (joinSpan row402 row403) (joinSpan row404 row405)))) (joinSpan (joinSpan (joinSpan row406 (joinSpan row407 row408)) (joinSpan (joinSpan row409 row410) (joinSpan row411 row412))) (joinSpan (joinSpan (joinSpan row413 row414) (joinSpan row415 row416)) (joinSpan (joinSpan row417 row418) (joinSpan row419 row420)))))

end Obligations.Audit.BookEarlySale
