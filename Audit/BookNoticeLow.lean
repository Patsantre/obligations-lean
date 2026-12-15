import Audit.BookNoticeRace
namespace Obligations.Audit.BookEarlySale
open Surety BookFill BookFill.ChargeTests
set_option maxRecDepth 12288
set_option maxHeartbeats 8000000

private theorem chunkNotice0 : span testNotice 0 25 :=
  checkedSpan testNotice 0 25 rfl

private theorem chunkNotice25 : span testNotice 25 50 :=
  checkedSpan testNotice 25 25 rfl

private theorem chunkNotice50 : span testNotice 50 75 :=
  checkedSpan testNotice 50 25 rfl

private theorem chunkNotice75 : span testNotice 75 100 :=
  checkedSpan testNotice 75 25 rfl

private theorem chunkNotice100 : span testNotice 100 125 :=
  checkedSpan testNotice 100 25 rfl

private theorem chunkNotice125 : span testNotice 125 150 :=
  checkedSpan testNotice 125 25 rfl

private theorem chunkNotice150 : span testNotice 150 175 :=
  checkedSpan testNotice 150 25 rfl

private theorem chunkNotice175 : span testNotice 175 200 :=
  checkedSpan testNotice 175 25 rfl

theorem allNoticeLow : span testNotice 0 200 :=
  (joinSpan (joinSpan (joinSpan chunkNotice0
    chunkNotice25)
    (joinSpan chunkNotice50
    chunkNotice75))
    (joinSpan (joinSpan chunkNotice100
    chunkNotice125)
    (joinSpan chunkNotice150
    chunkNotice175)))

end Obligations.Audit.BookEarlySale
