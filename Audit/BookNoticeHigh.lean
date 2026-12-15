import Audit.BookNoticeRace
namespace Obligations.Audit.BookEarlySale
open Surety BookFill BookFill.ChargeTests
set_option maxRecDepth 12288
set_option maxHeartbeats 8000000

private theorem chunkNotice600 : span testNotice 600 625 :=
  checkedSpan testNotice 600 25 rfl

private theorem chunkNotice625 : span testNotice 625 650 :=
  checkedSpan testNotice 625 25 rfl

private theorem chunkNotice650 : span testNotice 650 675 :=
  checkedSpan testNotice 650 25 rfl

private theorem chunkNotice675 : span testNotice 675 700 :=
  checkedSpan testNotice 675 25 rfl

private theorem chunkNotice700 : span testNotice 700 725 :=
  checkedSpan testNotice 700 25 rfl

private theorem chunkNotice725 : span testNotice 725 750 :=
  checkedSpan testNotice 725 25 rfl

private theorem chunkNotice750 : span testNotice 750 775 :=
  checkedSpan testNotice 750 25 rfl

private theorem chunkNotice775 : span testNotice 775 800 :=
  checkedSpan testNotice 775 25 rfl

theorem allNoticeHigh : span testNotice 600 800 :=
  (joinSpan (joinSpan (joinSpan chunkNotice600
    chunkNotice625)
    (joinSpan chunkNotice650
    chunkNotice675))
    (joinSpan (joinSpan chunkNotice700
    chunkNotice725)
    (joinSpan chunkNotice750
    chunkNotice775)))

end Obligations.Audit.BookEarlySale
