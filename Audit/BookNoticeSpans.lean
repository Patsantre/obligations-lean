import Audit.BookNoticeLow
import Audit.BookNoticeSmall
import Audit.BookNoticeMiddle
import Audit.BookNoticeHigh
import Audit.BookNoticeFull
namespace Obligations.Audit.BookEarlySale
open Surety BookFill BookFill.ChargeTests
set_option maxRecDepth 12288
set_option maxHeartbeats 8000000

theorem allNotice : span testNotice 0 1001 :=
  joinSpan (joinSpan allNoticeLow allNoticeSmall)
    (joinSpan allNoticeMiddle (joinSpan allNoticeHigh allNoticeFull))

end Obligations.Audit.BookEarlySale
