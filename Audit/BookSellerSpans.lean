import Audit.BookSellerFrom1
import Audit.BookSellerFrom76
import Audit.BookSellerFrom151
import Audit.BookSellerFrom226
import Audit.BookSellerFrom301
import Audit.BookSellerFrom376
import Audit.BookSellerFrom451
import Audit.BookSellerFrom526
namespace Obligations.Audit.BookSeller
open Surety BookFill BookFill.ChargeTests ClaimTransfer Warranty BookEarlySale
set_option maxRecDepth 12288
set_option maxHeartbeats 8000000

theorem everySale : span checkSale 1 601 :=
  (joinSpan (joinSpan (joinSpan checkedFrom1 checkedFrom76) (joinSpan checkedFrom151 checkedFrom226)) (joinSpan (joinSpan checkedFrom301 checkedFrom376) (joinSpan checkedFrom451 checkedFrom526)))

end Obligations.Audit.BookSeller
