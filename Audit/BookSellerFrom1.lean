import Audit.BookSellerCases
namespace Obligations.Audit.BookSeller
open Surety BookFill BookFill.ChargeTests ClaimTransfer Warranty BookEarlySale
set_option maxRecDepth 12288
set_option maxHeartbeats 8000000

private theorem row1 : span checkSale 1 6 := checkedSpan checkSale 1 5 rfl

private theorem row6 : span checkSale 6 11 := checkedSpan checkSale 6 5 rfl

private theorem row11 : span checkSale 11 16 := checkedSpan checkSale 11 5 rfl

private theorem row16 : span checkSale 16 21 := checkedSpan checkSale 16 5 rfl

private theorem row21 : span checkSale 21 26 := checkedSpan checkSale 21 5 rfl

private theorem row26 : span checkSale 26 31 := checkedSpan checkSale 26 5 rfl

private theorem row31 : span checkSale 31 36 := checkedSpan checkSale 31 5 rfl

private theorem row36 : span checkSale 36 41 := checkedSpan checkSale 36 5 rfl

private theorem row41 : span checkSale 41 46 := checkedSpan checkSale 41 5 rfl

private theorem row46 : span checkSale 46 51 := checkedSpan checkSale 46 5 rfl

private theorem row51 : span checkSale 51 56 := checkedSpan checkSale 51 5 rfl

private theorem row56 : span checkSale 56 61 := checkedSpan checkSale 56 5 rfl

private theorem row61 : span checkSale 61 66 := checkedSpan checkSale 61 5 rfl

private theorem row66 : span checkSale 66 71 := checkedSpan checkSale 66 5 rfl

private theorem row71 : span checkSale 71 76 := checkedSpan checkSale 71 5 rfl

theorem checkedFrom1 : span checkSale 1 76 :=
  (joinSpan (joinSpan (joinSpan row1 (joinSpan row6 row11)) (joinSpan (joinSpan row16 row21) (joinSpan row26 row31))) (joinSpan (joinSpan (joinSpan row36 row41) (joinSpan row46 row51)) (joinSpan (joinSpan row56 row61) (joinSpan row66 row71))))

end Obligations.Audit.BookSeller
