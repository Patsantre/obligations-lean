import Audit.BookSellerCases
namespace Obligations.Audit.BookSeller
open Surety BookFill BookFill.ChargeTests ClaimTransfer Warranty BookEarlySale
set_option maxRecDepth 12288
set_option maxHeartbeats 8000000

private theorem row76 : span checkSale 76 81 := checkedSpan checkSale 76 5 rfl

private theorem row81 : span checkSale 81 86 := checkedSpan checkSale 81 5 rfl

private theorem row86 : span checkSale 86 91 := checkedSpan checkSale 86 5 rfl

private theorem row91 : span checkSale 91 96 := checkedSpan checkSale 91 5 rfl

private theorem row96 : span checkSale 96 101 := checkedSpan checkSale 96 5 rfl

private theorem row101 : span checkSale 101 106 := checkedSpan checkSale 101 5 rfl

private theorem row106 : span checkSale 106 111 := checkedSpan checkSale 106 5 rfl

private theorem row111 : span checkSale 111 116 := checkedSpan checkSale 111 5 rfl

private theorem row116 : span checkSale 116 121 := checkedSpan checkSale 116 5 rfl

private theorem row121 : span checkSale 121 126 := checkedSpan checkSale 121 5 rfl

private theorem row126 : span checkSale 126 131 := checkedSpan checkSale 126 5 rfl

private theorem row131 : span checkSale 131 136 := checkedSpan checkSale 131 5 rfl

private theorem row136 : span checkSale 136 141 := checkedSpan checkSale 136 5 rfl

private theorem row141 : span checkSale 141 146 := checkedSpan checkSale 141 5 rfl

private theorem row146 : span checkSale 146 151 := checkedSpan checkSale 146 5 rfl

theorem checkedFrom76 : span checkSale 76 151 :=
  (joinSpan (joinSpan (joinSpan row76 (joinSpan row81 row86)) (joinSpan (joinSpan row91 row96) (joinSpan row101 row106))) (joinSpan (joinSpan (joinSpan row111 row116) (joinSpan row121 row126)) (joinSpan (joinSpan row131 row136) (joinSpan row141 row146))))

end Obligations.Audit.BookSeller
