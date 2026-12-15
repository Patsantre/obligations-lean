import Audit.BookNoticeRace
namespace Obligations.Audit.BookEarlySale
open Surety BookFill BookFill.ChargeTests
set_option maxRecDepth 12288
set_option maxHeartbeats 8000000

private theorem chunkNotice400 : span testNotice 400 425 :=
  checkedSpan testNotice 400 25 rfl

private theorem chunkNotice425 : span testNotice 425 450 :=
  checkedSpan testNotice 425 25 rfl

private theorem chunkNotice450 : span testNotice 450 475 :=
  checkedSpan testNotice 450 25 rfl

private theorem chunkNotice475 : span testNotice 475 500 :=
  checkedSpan testNotice 475 25 rfl

private theorem chunkNotice500 : span testNotice 500 525 :=
  checkedSpan testNotice 500 25 rfl

private theorem chunkNotice525 : span testNotice 525 550 :=
  checkedSpan testNotice 525 25 rfl

private theorem chunkNotice550 : span testNotice 550 575 :=
  checkedSpan testNotice 550 25 rfl

private theorem chunkNotice575 : span testNotice 575 600 :=
  checkedSpan testNotice 575 25 rfl

theorem allNoticeMiddle : span testNotice 400 600 :=
  (joinSpan (joinSpan (joinSpan chunkNotice400
    chunkNotice425)
    (joinSpan chunkNotice450
    chunkNotice475))
    (joinSpan (joinSpan chunkNotice500
    chunkNotice525)
    (joinSpan chunkNotice550
    chunkNotice575)))

end Obligations.Audit.BookEarlySale
