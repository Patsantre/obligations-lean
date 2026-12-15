import Audit.BookNoticeRace
namespace Obligations.Audit.BookEarlySale
open Surety BookFill BookFill.ChargeTests
set_option maxRecDepth 12288
set_option maxHeartbeats 8000000

private theorem chunkNotice200 : span testNotice 200 225 :=
  checkedSpan testNotice 200 25 rfl

private theorem chunkNotice225 : span testNotice 225 250 :=
  checkedSpan testNotice 225 25 rfl

private theorem chunkNotice250 : span testNotice 250 275 :=
  checkedSpan testNotice 250 25 rfl

private theorem chunkNotice275 : span testNotice 275 300 :=
  checkedSpan testNotice 275 25 rfl

private theorem chunkNotice300 : span testNotice 300 325 :=
  checkedSpan testNotice 300 25 rfl

private theorem chunkNotice325 : span testNotice 325 350 :=
  checkedSpan testNotice 325 25 rfl

private theorem chunkNotice350 : span testNotice 350 375 :=
  checkedSpan testNotice 350 25 rfl

private theorem chunkNotice375 : span testNotice 375 400 :=
  checkedSpan testNotice 375 25 rfl

theorem allNoticeSmall : span testNotice 200 400 :=
  (joinSpan (joinSpan (joinSpan chunkNotice200
    chunkNotice225)
    (joinSpan chunkNotice250
    chunkNotice275))
    (joinSpan (joinSpan chunkNotice300
    chunkNotice325)
    (joinSpan chunkNotice350
    chunkNotice375)))

end Obligations.Audit.BookEarlySale
