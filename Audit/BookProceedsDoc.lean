import Audit.BookProceedsInterval
namespace Obligations.Audit.BookEarlySale
open Surety BookFill BookFill.ChargeTests
set_option maxRecDepth 12288
set_option maxHeartbeats 8000000

private theorem chunkDoc251 : span testDoc 251 276 :=
  checkedSpan testDoc 251 25 rfl

private theorem chunkDoc276 : span testDoc 276 301 :=
  checkedSpan testDoc 276 25 rfl

private theorem chunkDoc301 : span testDoc 301 326 :=
  checkedSpan testDoc 301 25 rfl

private theorem chunkDoc326 : span testDoc 326 351 :=
  checkedSpan testDoc 326 25 rfl

private theorem chunkDoc351 : span testDoc 351 376 :=
  checkedSpan testDoc 351 25 rfl

private theorem chunkDoc376 : span testDoc 376 401 :=
  checkedSpan testDoc 376 25 rfl

private theorem chunkDoc401 : span testDoc 401 426 :=
  checkedSpan testDoc 401 25 rfl

private theorem chunkDoc426 : span testDoc 426 451 :=
  checkedSpan testDoc 426 25 rfl

private theorem chunkDoc451 : span testDoc 451 476 :=
  checkedSpan testDoc 451 25 rfl

private theorem chunkDoc476 : span testDoc 476 501 :=
  checkedSpan testDoc 476 25 rfl

private theorem chunkDoc501 : span testDoc 501 526 :=
  checkedSpan testDoc 501 25 rfl

private theorem chunkDoc526 : span testDoc 526 551 :=
  checkedSpan testDoc 526 25 rfl

private theorem chunkDoc551 : span testDoc 551 576 :=
  checkedSpan testDoc 551 25 rfl

private theorem chunkDoc576 : span testDoc 576 601 :=
  checkedSpan testDoc 576 25 rfl

private theorem chunkDoc601 : span testDoc 601 626 :=
  checkedSpan testDoc 601 25 rfl

private theorem chunkDoc626 : span testDoc 626 651 :=
  checkedSpan testDoc 626 25 rfl

private theorem chunkDoc651 : span testDoc 651 676 :=
  checkedSpan testDoc 651 25 rfl

private theorem chunkDoc676 : span testDoc 676 701 :=
  checkedSpan testDoc 676 25 rfl

private theorem chunkDoc701 : span testDoc 701 726 :=
  checkedSpan testDoc 701 25 rfl

private theorem chunkDoc726 : span testDoc 726 751 :=
  checkedSpan testDoc 726 25 rfl

private theorem chunkDoc751 : span testDoc 751 776 :=
  checkedSpan testDoc 751 25 rfl

private theorem chunkDoc776 : span testDoc 776 801 :=
  checkedSpan testDoc 776 25 rfl

private theorem chunkDoc801 : span testDoc 801 826 :=
  checkedSpan testDoc 801 25 rfl

private theorem chunkDoc826 : span testDoc 826 851 :=
  checkedSpan testDoc 826 25 rfl

private theorem chunkDoc851 : span testDoc 851 876 :=
  checkedSpan testDoc 851 25 rfl

private theorem chunkDoc876 : span testDoc 876 901 :=
  checkedSpan testDoc 876 25 rfl

private theorem chunkDoc901 : span testDoc 901 926 :=
  checkedSpan testDoc 901 25 rfl

private theorem chunkDoc926 : span testDoc 926 951 :=
  checkedSpan testDoc 926 25 rfl

private theorem chunkDoc951 : span testDoc 951 976 :=
  checkedSpan testDoc 951 25 rfl

private theorem chunkDoc976 : span testDoc 976 1001 :=
  checkedSpan testDoc 976 25 rfl

theorem allDoc : span testDoc 251 1001 :=
  (joinSpan (joinSpan (joinSpan (joinSpan chunkDoc251
    (joinSpan chunkDoc276
    chunkDoc301))
    (joinSpan (joinSpan chunkDoc326
    chunkDoc351)
    (joinSpan chunkDoc376
    chunkDoc401)))
    (joinSpan (joinSpan (joinSpan chunkDoc426
    chunkDoc451)
    (joinSpan chunkDoc476
    chunkDoc501))
    (joinSpan (joinSpan chunkDoc526
    chunkDoc551)
    (joinSpan chunkDoc576
    chunkDoc601))))
    (joinSpan (joinSpan (joinSpan chunkDoc626
    (joinSpan chunkDoc651
    chunkDoc676))
    (joinSpan (joinSpan chunkDoc701
    chunkDoc726)
    (joinSpan chunkDoc751
    chunkDoc776)))
    (joinSpan (joinSpan (joinSpan chunkDoc801
    chunkDoc826)
    (joinSpan chunkDoc851
    chunkDoc876))
    (joinSpan (joinSpan chunkDoc901
    chunkDoc926)
    (joinSpan chunkDoc951
    chunkDoc976)))))

end Obligations.Audit.BookEarlySale
