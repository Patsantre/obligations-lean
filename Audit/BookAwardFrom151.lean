import Audit.BookAwardRange
namespace Obligations.Audit.BookEarlySale
open Surety BookFill BookFill.ChargeTests ClaimTransfer
set_option maxRecDepth 12288
set_option maxHeartbeats 8000000

private theorem row151 : span allCredits 151 152 := singleCredit 151 rfl

private theorem row152 : span allCredits 152 153 := singleCredit 152 rfl

private theorem row153 : span allCredits 153 154 := singleCredit 153 rfl

private theorem row154 : span allCredits 154 155 := singleCredit 154 rfl

private theorem row155 : span allCredits 155 156 := singleCredit 155 rfl

private theorem row156 : span allCredits 156 157 := singleCredit 156 rfl

private theorem row157 : span allCredits 157 158 := singleCredit 157 rfl

private theorem row158 : span allCredits 158 159 := singleCredit 158 rfl

private theorem row159 : span allCredits 159 160 := singleCredit 159 rfl

private theorem row160 : span allCredits 160 161 := singleCredit 160 rfl

private theorem row161 : span allCredits 161 162 := singleCredit 161 rfl

private theorem row162 : span allCredits 162 163 := singleCredit 162 rfl

private theorem row163 : span allCredits 163 164 := singleCredit 163 rfl

private theorem row164 : span allCredits 164 165 := singleCredit 164 rfl

private theorem row165 : span allCredits 165 166 := singleCredit 165 rfl

private theorem row166 : span allCredits 166 167 := singleCredit 166 rfl

private theorem row167 : span allCredits 167 168 := singleCredit 167 rfl

private theorem row168 : span allCredits 168 169 := singleCredit 168 rfl

private theorem row169 : span allCredits 169 170 := singleCredit 169 rfl

private theorem row170 : span allCredits 170 171 := singleCredit 170 rfl

private theorem row171 : span allCredits 171 172 := singleCredit 171 rfl

private theorem row172 : span allCredits 172 173 := singleCredit 172 rfl

private theorem row173 : span allCredits 173 174 := singleCredit 173 rfl

private theorem row174 : span allCredits 174 175 := singleCredit 174 rfl

private theorem row175 : span allCredits 175 176 := singleCredit 175 rfl

private theorem row176 : span allCredits 176 177 := singleCredit 176 rfl

private theorem row177 : span allCredits 177 178 := singleCredit 177 rfl

private theorem row178 : span allCredits 178 179 := singleCredit 178 rfl

private theorem row179 : span allCredits 179 180 := singleCredit 179 rfl

private theorem row180 : span allCredits 180 181 := singleCredit 180 rfl

theorem awardsFrom151 : span allCredits 151 181 :=
  (joinSpan (joinSpan (joinSpan (joinSpan row151 (joinSpan row152 row153)) (joinSpan (joinSpan row154 row155) (joinSpan row156 row157))) (joinSpan (joinSpan (joinSpan row158 row159) (joinSpan row160 row161)) (joinSpan (joinSpan row162 row163) (joinSpan row164 row165)))) (joinSpan (joinSpan (joinSpan row166 (joinSpan row167 row168)) (joinSpan (joinSpan row169 row170) (joinSpan row171 row172))) (joinSpan (joinSpan (joinSpan row173 row174) (joinSpan row175 row176)) (joinSpan (joinSpan row177 row178) (joinSpan row179 row180)))))

end Obligations.Audit.BookEarlySale
