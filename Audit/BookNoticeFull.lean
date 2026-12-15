import Audit.BookNoticeRace
namespace Obligations.Audit.BookEarlySale
open Surety BookFill BookFill.ChargeTests
set_option maxRecDepth 12288
set_option maxHeartbeats 8000000

private theorem chunkNotice800 : span testNotice 800 825 :=
  checkedSpan testNotice 800 25 rfl

private theorem chunkNotice825 : span testNotice 825 850 :=
  checkedSpan testNotice 825 25 rfl

private theorem chunkNotice850 : span testNotice 850 875 :=
  checkedSpan testNotice 850 25 rfl

private theorem chunkNotice875 : span testNotice 875 900 :=
  checkedSpan testNotice 875 25 rfl

private theorem chunkNotice900 : span testNotice 900 925 :=
  checkedSpan testNotice 900 25 rfl

private theorem chunkNotice925 : span testNotice 925 950 :=
  checkedSpan testNotice 925 25 rfl

private theorem chunkNotice950 : span testNotice 950 975 :=
  checkedSpan testNotice 950 25 rfl

private theorem chunkNotice975 : span testNotice 975 1000 :=
  checkedSpan testNotice 975 25 rfl

private theorem chunkNotice1000 : span testNotice 1000 1001 :=
  checkedSpan testNotice 1000 1 rfl

theorem allNoticeFull : span testNotice 800 1001 :=
  (joinSpan (joinSpan (joinSpan chunkNotice800
    chunkNotice825)
    (joinSpan chunkNotice850
    chunkNotice875))
    (joinSpan (joinSpan chunkNotice900
    chunkNotice925)
    (joinSpan chunkNotice950
    (joinSpan chunkNotice975
    chunkNotice1000))))

end Obligations.Audit.BookEarlySale
