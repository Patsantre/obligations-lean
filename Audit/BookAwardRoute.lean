import Audit.BookAwardCheck
namespace Obligations.Audit.BookEarlySale
open Surety BookFill BookFill.ChargeTests ClaimTransfer
set_option maxRecDepth 12288
set_option maxHeartbeats 8000000

private theorem extra351 : span testRoute 351 376 := checkedSpan testRoute 351 25 rfl

private theorem extra376 : span testRoute 376 401 := checkedSpan testRoute 376 25 rfl

private theorem extra401 : span testRoute 401 426 := checkedSpan testRoute 401 25 rfl

private theorem extra426 : span testRoute 426 451 := checkedSpan testRoute 426 25 rfl

private theorem extra451 : span testRoute 451 476 := checkedSpan testRoute 451 25 rfl

private theorem extra476 : span testRoute 476 501 := checkedSpan testRoute 476 25 rfl

theorem routes500 : span testRoute 1 501 :=
  (joinSpan (joinSpan allRoute (joinSpan extra351 extra376)) (joinSpan (joinSpan extra401 extra426) (joinSpan extra451 extra476)))

end Obligations.Audit.BookEarlySale
