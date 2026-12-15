import Audit.BookAwardRange
namespace Obligations.Audit.BookEarlySale
open Surety BookFill BookFill.ChargeTests ClaimTransfer
set_option maxRecDepth 12288
set_option maxHeartbeats 8000000

private theorem row241 : span allCredits 241 242 := singleCredit 241 rfl

private theorem row242 : span allCredits 242 243 := singleCredit 242 rfl

private theorem row243 : span allCredits 243 244 := singleCredit 243 rfl

private theorem row244 : span allCredits 244 245 := singleCredit 244 rfl

private theorem row245 : span allCredits 245 246 := singleCredit 245 rfl

private theorem row246 : span allCredits 246 247 := singleCredit 246 rfl

private theorem row247 : span allCredits 247 248 := singleCredit 247 rfl

private theorem row248 : span allCredits 248 249 := singleCredit 248 rfl

private theorem row249 : span allCredits 249 250 := singleCredit 249 rfl

private theorem row250 : span allCredits 250 251 := singleCredit 250 rfl

private theorem row251 : span allCredits 251 252 := singleCredit 251 rfl

private theorem row252 : span allCredits 252 253 := singleCredit 252 rfl

private theorem row253 : span allCredits 253 254 := singleCredit 253 rfl

private theorem row254 : span allCredits 254 255 := singleCredit 254 rfl

private theorem row255 : span allCredits 255 256 := singleCredit 255 rfl

private theorem row256 : span allCredits 256 257 := singleCredit 256 rfl

private theorem row257 : span allCredits 257 258 := singleCredit 257 rfl

private theorem row258 : span allCredits 258 259 := singleCredit 258 rfl

private theorem row259 : span allCredits 259 260 := singleCredit 259 rfl

private theorem row260 : span allCredits 260 261 := singleCredit 260 rfl

private theorem row261 : span allCredits 261 262 := singleCredit 261 rfl

private theorem row262 : span allCredits 262 263 := singleCredit 262 rfl

private theorem row263 : span allCredits 263 264 := singleCredit 263 rfl

private theorem row264 : span allCredits 264 265 := singleCredit 264 rfl

private theorem row265 : span allCredits 265 266 := singleCredit 265 rfl

private theorem row266 : span allCredits 266 267 := singleCredit 266 rfl

private theorem row267 : span allCredits 267 268 := singleCredit 267 rfl

private theorem row268 : span allCredits 268 269 := singleCredit 268 rfl

private theorem row269 : span allCredits 269 270 := singleCredit 269 rfl

private theorem row270 : span allCredits 270 271 := singleCredit 270 rfl

theorem awardsFrom241 : span allCredits 241 271 :=
  (joinSpan (joinSpan (joinSpan (joinSpan row241 (joinSpan row242 row243)) (joinSpan (joinSpan row244 row245) (joinSpan row246 row247))) (joinSpan (joinSpan (joinSpan row248 row249) (joinSpan row250 row251)) (joinSpan (joinSpan row252 row253) (joinSpan row254 row255)))) (joinSpan (joinSpan (joinSpan row256 (joinSpan row257 row258)) (joinSpan (joinSpan row259 row260) (joinSpan row261 row262))) (joinSpan (joinSpan (joinSpan row263 row264) (joinSpan row265 row266)) (joinSpan (joinSpan row267 row268) (joinSpan row269 row270)))))

end Obligations.Audit.BookEarlySale
