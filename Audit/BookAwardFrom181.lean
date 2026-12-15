import Audit.BookAwardRange
namespace Obligations.Audit.BookEarlySale
open Surety BookFill BookFill.ChargeTests ClaimTransfer
set_option maxRecDepth 12288
set_option maxHeartbeats 8000000

private theorem row181 : span allCredits 181 182 := singleCredit 181 rfl

private theorem row182 : span allCredits 182 183 := singleCredit 182 rfl

private theorem row183 : span allCredits 183 184 := singleCredit 183 rfl

private theorem row184 : span allCredits 184 185 := singleCredit 184 rfl

private theorem row185 : span allCredits 185 186 := singleCredit 185 rfl

private theorem row186 : span allCredits 186 187 := singleCredit 186 rfl

private theorem row187 : span allCredits 187 188 := singleCredit 187 rfl

private theorem row188 : span allCredits 188 189 := singleCredit 188 rfl

private theorem row189 : span allCredits 189 190 := singleCredit 189 rfl

private theorem row190 : span allCredits 190 191 := singleCredit 190 rfl

private theorem row191 : span allCredits 191 192 := singleCredit 191 rfl

private theorem row192 : span allCredits 192 193 := singleCredit 192 rfl

private theorem row193 : span allCredits 193 194 := singleCredit 193 rfl

private theorem row194 : span allCredits 194 195 := singleCredit 194 rfl

private theorem row195 : span allCredits 195 196 := singleCredit 195 rfl

private theorem row196 : span allCredits 196 197 := singleCredit 196 rfl

private theorem row197 : span allCredits 197 198 := singleCredit 197 rfl

private theorem row198 : span allCredits 198 199 := singleCredit 198 rfl

private theorem row199 : span allCredits 199 200 := singleCredit 199 rfl

private theorem row200 : span allCredits 200 201 := singleCredit 200 rfl

private theorem row201 : span allCredits 201 202 := singleCredit 201 rfl

private theorem row202 : span allCredits 202 203 := singleCredit 202 rfl

private theorem row203 : span allCredits 203 204 := singleCredit 203 rfl

private theorem row204 : span allCredits 204 205 := singleCredit 204 rfl

private theorem row205 : span allCredits 205 206 := singleCredit 205 rfl

private theorem row206 : span allCredits 206 207 := singleCredit 206 rfl

private theorem row207 : span allCredits 207 208 := singleCredit 207 rfl

private theorem row208 : span allCredits 208 209 := singleCredit 208 rfl

private theorem row209 : span allCredits 209 210 := singleCredit 209 rfl

private theorem row210 : span allCredits 210 211 := singleCredit 210 rfl

theorem awardsFrom181 : span allCredits 181 211 :=
  (joinSpan (joinSpan (joinSpan (joinSpan row181 (joinSpan row182 row183)) (joinSpan (joinSpan row184 row185) (joinSpan row186 row187))) (joinSpan (joinSpan (joinSpan row188 row189) (joinSpan row190 row191)) (joinSpan (joinSpan row192 row193) (joinSpan row194 row195)))) (joinSpan (joinSpan (joinSpan row196 (joinSpan row197 row198)) (joinSpan (joinSpan row199 row200) (joinSpan row201 row202))) (joinSpan (joinSpan (joinSpan row203 row204) (joinSpan row205 row206)) (joinSpan (joinSpan row207 row208) (joinSpan row209 row210)))))

end Obligations.Audit.BookEarlySale
