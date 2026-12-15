import Audit.BookProceedsInterval
namespace Obligations.Audit.BookEarlySale
open Surety BookFill BookFill.ChargeTests
set_option maxRecDepth 12288
set_option maxHeartbeats 8000000

private theorem chunkRoute1 : span testRoute 1 26 :=
  checkedSpan testRoute 1 25 rfl

private theorem chunkRoute26 : span testRoute 26 51 :=
  checkedSpan testRoute 26 25 rfl

private theorem chunkRoute51 : span testRoute 51 76 :=
  checkedSpan testRoute 51 25 rfl

private theorem chunkRoute76 : span testRoute 76 101 :=
  checkedSpan testRoute 76 25 rfl

private theorem chunkRoute101 : span testRoute 101 126 :=
  checkedSpan testRoute 101 25 rfl

private theorem chunkRoute126 : span testRoute 126 151 :=
  checkedSpan testRoute 126 25 rfl

private theorem chunkRoute151 : span testRoute 151 176 :=
  checkedSpan testRoute 151 25 rfl

private theorem chunkRoute176 : span testRoute 176 201 :=
  checkedSpan testRoute 176 25 rfl

private theorem chunkRoute201 : span testRoute 201 226 :=
  checkedSpan testRoute 201 25 rfl

private theorem chunkRoute226 : span testRoute 226 251 :=
  checkedSpan testRoute 226 25 rfl

private theorem chunkRoute251 : span testRoute 251 276 :=
  checkedSpan testRoute 251 25 rfl

private theorem chunkRoute276 : span testRoute 276 301 :=
  checkedSpan testRoute 276 25 rfl

private theorem chunkRoute301 : span testRoute 301 326 :=
  checkedSpan testRoute 301 25 rfl

private theorem chunkRoute326 : span testRoute 326 351 :=
  checkedSpan testRoute 326 25 rfl

theorem allRoute : span testRoute 1 351 :=
  (joinSpan (joinSpan (joinSpan chunkRoute1
    (joinSpan chunkRoute26
    chunkRoute51))
    (joinSpan (joinSpan chunkRoute76
    chunkRoute101)
    (joinSpan chunkRoute126
    chunkRoute151)))
    (joinSpan (joinSpan chunkRoute176
    (joinSpan chunkRoute201
    chunkRoute226))
    (joinSpan (joinSpan chunkRoute251
    chunkRoute276)
    (joinSpan chunkRoute301
    chunkRoute326))))

end Obligations.Audit.BookEarlySale
