import Audit.BookProceedsPositionLow
import Audit.BookProceedsPositionSmall
import Audit.BookProceedsPositionMiddle
import Audit.BookProceedsPositionHigh
import Audit.BookProceedsPositionFull
namespace Obligations.Audit.BookEarlySale
open Surety BookFill BookFill.ChargeTests
set_option maxRecDepth 12288
set_option maxHeartbeats 8000000

theorem allPosition : span testPosition 0 1001 :=
  joinSpan (joinSpan allPositionLow allPositionSmall)
    (joinSpan allPositionMiddle (joinSpan allPositionHigh allPositionFull))

end Obligations.Audit.BookEarlySale
