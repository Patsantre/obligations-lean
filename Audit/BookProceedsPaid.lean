import Audit.BookProceedsInterval
namespace Obligations.Audit.BookEarlySale
open Surety BookFill BookFill.ChargeTests
set_option maxRecDepth 12288
set_option maxHeartbeats 8000000

private theorem chunkDoc1 : span testDoc 1 26 :=
  checkedSpan testDoc 1 25 rfl

private theorem chunkDoc26 : span testDoc 26 51 :=
  checkedSpan testDoc 26 25 rfl

private theorem chunkDoc51 : span testDoc 51 76 :=
  checkedSpan testDoc 51 25 rfl

private theorem chunkDoc76 : span testDoc 76 101 :=
  checkedSpan testDoc 76 25 rfl

private theorem chunkDoc101 : span testDoc 101 126 :=
  checkedSpan testDoc 101 25 rfl

private theorem chunkDoc126 : span testDoc 126 151 :=
  checkedSpan testDoc 126 25 rfl

private theorem chunkDoc151 : span testDoc 151 176 :=
  checkedSpan testDoc 151 25 rfl

private theorem chunkDoc176 : span testDoc 176 201 :=
  checkedSpan testDoc 176 25 rfl

private theorem chunkDoc201 : span testDoc 201 226 :=
  checkedSpan testDoc 201 25 rfl

private theorem chunkDoc226 : span testDoc 226 251 :=
  checkedSpan testDoc 226 25 rfl

theorem paidDoc : span testDoc 1 251 :=
  (joinSpan (joinSpan (joinSpan chunkDoc1
    chunkDoc26)
    (joinSpan chunkDoc51
    (joinSpan chunkDoc76
    chunkDoc101)))
    (joinSpan (joinSpan chunkDoc126
    chunkDoc151)
    (joinSpan chunkDoc176
    (joinSpan chunkDoc201
    chunkDoc226))))

end Obligations.Audit.BookEarlySale
