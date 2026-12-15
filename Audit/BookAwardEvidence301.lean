import Audit.BookAwardEvidence
namespace Obligations.Audit.BookEarlySale
open Surety BookFill BookFill.ChargeTests ClaimTransfer
set_option maxRecDepth 12288
set_option maxHeartbeats 8000000

private theorem row301 : span checkEvidence 301 311 := checkedSpan checkEvidence 301 10 rfl

private theorem row311 : span checkEvidence 311 321 := checkedSpan checkEvidence 311 10 rfl

private theorem row321 : span checkEvidence 321 331 := checkedSpan checkEvidence 321 10 rfl

private theorem row331 : span checkEvidence 331 341 := checkedSpan checkEvidence 331 10 rfl

private theorem row341 : span checkEvidence 341 351 := checkedSpan checkEvidence 341 10 rfl

private theorem row351 : span checkEvidence 351 361 := checkedSpan checkEvidence 351 10 rfl

private theorem row361 : span checkEvidence 361 371 := checkedSpan checkEvidence 361 10 rfl

private theorem row371 : span checkEvidence 371 381 := checkedSpan checkEvidence 371 10 rfl

private theorem row381 : span checkEvidence 381 391 := checkedSpan checkEvidence 381 10 rfl

private theorem row391 : span checkEvidence 391 401 := checkedSpan checkEvidence 391 10 rfl

private theorem row401 : span checkEvidence 401 411 := checkedSpan checkEvidence 401 10 rfl

private theorem row411 : span checkEvidence 411 421 := checkedSpan checkEvidence 411 10 rfl

private theorem row421 : span checkEvidence 421 431 := checkedSpan checkEvidence 421 10 rfl

private theorem row431 : span checkEvidence 431 441 := checkedSpan checkEvidence 431 10 rfl

private theorem row441 : span checkEvidence 441 451 := checkedSpan checkEvidence 441 10 rfl

theorem proofFrom301 : span checkEvidence 301 451 :=
  (joinSpan (joinSpan (joinSpan row301 (joinSpan row311 row321)) (joinSpan (joinSpan row331 row341) (joinSpan row351 row361))) (joinSpan (joinSpan (joinSpan row371 row381) (joinSpan row391 row401)) (joinSpan (joinSpan row411 row421) (joinSpan row431 row441))))

end Obligations.Audit.BookEarlySale
