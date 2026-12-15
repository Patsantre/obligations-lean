import Audit.BookAwardEvidence
namespace Obligations.Audit.BookEarlySale
open Surety BookFill BookFill.ChargeTests ClaimTransfer
set_option maxRecDepth 12288
set_option maxHeartbeats 8000000

private theorem row151 : span checkEvidence 151 161 := checkedSpan checkEvidence 151 10 rfl

private theorem row161 : span checkEvidence 161 171 := checkedSpan checkEvidence 161 10 rfl

private theorem row171 : span checkEvidence 171 181 := checkedSpan checkEvidence 171 10 rfl

private theorem row181 : span checkEvidence 181 191 := checkedSpan checkEvidence 181 10 rfl

private theorem row191 : span checkEvidence 191 201 := checkedSpan checkEvidence 191 10 rfl

private theorem row201 : span checkEvidence 201 211 := checkedSpan checkEvidence 201 10 rfl

private theorem row211 : span checkEvidence 211 221 := checkedSpan checkEvidence 211 10 rfl

private theorem row221 : span checkEvidence 221 231 := checkedSpan checkEvidence 221 10 rfl

private theorem row231 : span checkEvidence 231 241 := checkedSpan checkEvidence 231 10 rfl

private theorem row241 : span checkEvidence 241 251 := checkedSpan checkEvidence 241 10 rfl

private theorem row251 : span checkEvidence 251 261 := checkedSpan checkEvidence 251 10 rfl

private theorem row261 : span checkEvidence 261 271 := checkedSpan checkEvidence 261 10 rfl

private theorem row271 : span checkEvidence 271 281 := checkedSpan checkEvidence 271 10 rfl

private theorem row281 : span checkEvidence 281 291 := checkedSpan checkEvidence 281 10 rfl

private theorem row291 : span checkEvidence 291 301 := checkedSpan checkEvidence 291 10 rfl

theorem proofFrom151 : span checkEvidence 151 301 :=
  (joinSpan (joinSpan (joinSpan row151 (joinSpan row161 row171)) (joinSpan (joinSpan row181 row191) (joinSpan row201 row211))) (joinSpan (joinSpan (joinSpan row221 row231) (joinSpan row241 row251)) (joinSpan (joinSpan row261 row271) (joinSpan row281 row291))))

end Obligations.Audit.BookEarlySale
