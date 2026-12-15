import Audit.BookAwardEvidence
namespace Obligations.Audit.BookEarlySale
open Surety BookFill BookFill.ChargeTests ClaimTransfer
set_option maxRecDepth 12288
set_option maxHeartbeats 8000000

private theorem row451 : span checkEvidence 451 461 := checkedSpan checkEvidence 451 10 rfl

private theorem row461 : span checkEvidence 461 471 := checkedSpan checkEvidence 461 10 rfl

private theorem row471 : span checkEvidence 471 481 := checkedSpan checkEvidence 471 10 rfl

private theorem row481 : span checkEvidence 481 491 := checkedSpan checkEvidence 481 10 rfl

private theorem row491 : span checkEvidence 491 501 := checkedSpan checkEvidence 491 10 rfl

private theorem row501 : span checkEvidence 501 511 := checkedSpan checkEvidence 501 10 rfl

private theorem row511 : span checkEvidence 511 521 := checkedSpan checkEvidence 511 10 rfl

private theorem row521 : span checkEvidence 521 531 := checkedSpan checkEvidence 521 10 rfl

private theorem row531 : span checkEvidence 531 541 := checkedSpan checkEvidence 531 10 rfl

private theorem row541 : span checkEvidence 541 551 := checkedSpan checkEvidence 541 10 rfl

private theorem row551 : span checkEvidence 551 561 := checkedSpan checkEvidence 551 10 rfl

private theorem row561 : span checkEvidence 561 571 := checkedSpan checkEvidence 561 10 rfl

private theorem row571 : span checkEvidence 571 581 := checkedSpan checkEvidence 571 10 rfl

private theorem row581 : span checkEvidence 581 591 := checkedSpan checkEvidence 581 10 rfl

private theorem row591 : span checkEvidence 591 601 := checkedSpan checkEvidence 591 10 rfl

theorem proofFrom451 : span checkEvidence 451 601 :=
  (joinSpan (joinSpan (joinSpan row451 (joinSpan row461 row471)) (joinSpan (joinSpan row481 row491) (joinSpan row501 row511))) (joinSpan (joinSpan (joinSpan row521 row531) (joinSpan row541 row551)) (joinSpan (joinSpan row561 row571) (joinSpan row581 row591))))

end Obligations.Audit.BookEarlySale
