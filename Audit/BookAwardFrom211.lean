import Audit.BookAwardRange
namespace Obligations.Audit.BookEarlySale
open Surety BookFill BookFill.ChargeTests ClaimTransfer
set_option maxRecDepth 12288
set_option maxHeartbeats 8000000

private theorem row211 : span allCredits 211 212 := singleCredit 211 rfl

private theorem row212 : span allCredits 212 213 := singleCredit 212 rfl

private theorem row213 : span allCredits 213 214 := singleCredit 213 rfl

private theorem row214 : span allCredits 214 215 := singleCredit 214 rfl

private theorem row215 : span allCredits 215 216 := singleCredit 215 rfl

private theorem row216 : span allCredits 216 217 := singleCredit 216 rfl

private theorem row217 : span allCredits 217 218 := singleCredit 217 rfl

private theorem row218 : span allCredits 218 219 := singleCredit 218 rfl

private theorem row219 : span allCredits 219 220 := singleCredit 219 rfl

private theorem row220 : span allCredits 220 221 := singleCredit 220 rfl

private theorem row221 : span allCredits 221 222 := singleCredit 221 rfl

private theorem row222 : span allCredits 222 223 := singleCredit 222 rfl

private theorem row223 : span allCredits 223 224 := singleCredit 223 rfl

private theorem row224 : span allCredits 224 225 := singleCredit 224 rfl

private theorem row225 : span allCredits 225 226 := singleCredit 225 rfl

private theorem row226 : span allCredits 226 227 := singleCredit 226 rfl

private theorem row227 : span allCredits 227 228 := singleCredit 227 rfl

private theorem row228 : span allCredits 228 229 := singleCredit 228 rfl

private theorem row229 : span allCredits 229 230 := singleCredit 229 rfl

private theorem row230 : span allCredits 230 231 := singleCredit 230 rfl

private theorem row231 : span allCredits 231 232 := singleCredit 231 rfl

private theorem row232 : span allCredits 232 233 := singleCredit 232 rfl

private theorem row233 : span allCredits 233 234 := singleCredit 233 rfl

private theorem row234 : span allCredits 234 235 := singleCredit 234 rfl

private theorem row235 : span allCredits 235 236 := singleCredit 235 rfl

private theorem row236 : span allCredits 236 237 := singleCredit 236 rfl

private theorem row237 : span allCredits 237 238 := singleCredit 237 rfl

private theorem row238 : span allCredits 238 239 := singleCredit 238 rfl

private theorem row239 : span allCredits 239 240 := singleCredit 239 rfl

private theorem row240 : span allCredits 240 241 := singleCredit 240 rfl

theorem awardsFrom211 : span allCredits 211 241 :=
  (joinSpan (joinSpan (joinSpan (joinSpan row211 (joinSpan row212 row213)) (joinSpan (joinSpan row214 row215) (joinSpan row216 row217))) (joinSpan (joinSpan (joinSpan row218 row219) (joinSpan row220 row221)) (joinSpan (joinSpan row222 row223) (joinSpan row224 row225)))) (joinSpan (joinSpan (joinSpan row226 (joinSpan row227 row228)) (joinSpan (joinSpan row229 row230) (joinSpan row231 row232))) (joinSpan (joinSpan (joinSpan row233 row234) (joinSpan row235 row236)) (joinSpan (joinSpan row237 row238) (joinSpan row239 row240)))))

end Obligations.Audit.BookEarlySale
