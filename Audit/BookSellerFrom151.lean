import Audit.BookSellerCases
namespace Obligations.Audit.BookSeller
open Surety BookFill BookFill.ChargeTests ClaimTransfer Warranty BookEarlySale
set_option maxRecDepth 12288
set_option maxHeartbeats 8000000

private theorem row151 : span checkSale 151 156 := checkedSpan checkSale 151 5 rfl

private theorem row156 : span checkSale 156 161 := checkedSpan checkSale 156 5 rfl

private theorem row161 : span checkSale 161 166 := checkedSpan checkSale 161 5 rfl

private theorem row166 : span checkSale 166 171 := checkedSpan checkSale 166 5 rfl

private theorem row171 : span checkSale 171 176 := checkedSpan checkSale 171 5 rfl

private theorem row176 : span checkSale 176 181 := checkedSpan checkSale 176 5 rfl

private theorem row181 : span checkSale 181 186 := checkedSpan checkSale 181 5 rfl

private theorem row186 : span checkSale 186 191 := checkedSpan checkSale 186 5 rfl

private theorem row191 : span checkSale 191 196 := checkedSpan checkSale 191 5 rfl

private theorem row196 : span checkSale 196 201 := checkedSpan checkSale 196 5 rfl

private theorem row201 : span checkSale 201 206 := checkedSpan checkSale 201 5 rfl

private theorem row206 : span checkSale 206 211 := checkedSpan checkSale 206 5 rfl

private theorem row211 : span checkSale 211 216 := checkedSpan checkSale 211 5 rfl

private theorem row216 : span checkSale 216 221 := checkedSpan checkSale 216 5 rfl

private theorem row221 : span checkSale 221 226 := checkedSpan checkSale 221 5 rfl

theorem checkedFrom151 : span checkSale 151 226 :=
  (joinSpan (joinSpan (joinSpan row151 (joinSpan row156 row161)) (joinSpan (joinSpan row166 row171) (joinSpan row176 row181))) (joinSpan (joinSpan (joinSpan row186 row191) (joinSpan row196 row201)) (joinSpan (joinSpan row206 row211) (joinSpan row216 row221))))

end Obligations.Audit.BookSeller
