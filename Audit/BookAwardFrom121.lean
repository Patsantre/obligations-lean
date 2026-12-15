import Audit.BookAwardRange
namespace Obligations.Audit.BookEarlySale
open Surety BookFill BookFill.ChargeTests ClaimTransfer
set_option maxRecDepth 12288
set_option maxHeartbeats 8000000

private theorem row121 : span allCredits 121 122 := singleCredit 121 rfl

private theorem row122 : span allCredits 122 123 := singleCredit 122 rfl

private theorem row123 : span allCredits 123 124 := singleCredit 123 rfl

private theorem row124 : span allCredits 124 125 := singleCredit 124 rfl

private theorem row125 : span allCredits 125 126 := singleCredit 125 rfl

private theorem row126 : span allCredits 126 127 := singleCredit 126 rfl

private theorem row127 : span allCredits 127 128 := singleCredit 127 rfl

private theorem row128 : span allCredits 128 129 := singleCredit 128 rfl

private theorem row129 : span allCredits 129 130 := singleCredit 129 rfl

private theorem row130 : span allCredits 130 131 := singleCredit 130 rfl

private theorem row131 : span allCredits 131 132 := singleCredit 131 rfl

private theorem row132 : span allCredits 132 133 := singleCredit 132 rfl

private theorem row133 : span allCredits 133 134 := singleCredit 133 rfl

private theorem row134 : span allCredits 134 135 := singleCredit 134 rfl

private theorem row135 : span allCredits 135 136 := singleCredit 135 rfl

private theorem row136 : span allCredits 136 137 := singleCredit 136 rfl

private theorem row137 : span allCredits 137 138 := singleCredit 137 rfl

private theorem row138 : span allCredits 138 139 := singleCredit 138 rfl

private theorem row139 : span allCredits 139 140 := singleCredit 139 rfl

private theorem row140 : span allCredits 140 141 := singleCredit 140 rfl

private theorem row141 : span allCredits 141 142 := singleCredit 141 rfl

private theorem row142 : span allCredits 142 143 := singleCredit 142 rfl

private theorem row143 : span allCredits 143 144 := singleCredit 143 rfl

private theorem row144 : span allCredits 144 145 := singleCredit 144 rfl

private theorem row145 : span allCredits 145 146 := singleCredit 145 rfl

private theorem row146 : span allCredits 146 147 := singleCredit 146 rfl

private theorem row147 : span allCredits 147 148 := singleCredit 147 rfl

private theorem row148 : span allCredits 148 149 := singleCredit 148 rfl

private theorem row149 : span allCredits 149 150 := singleCredit 149 rfl

private theorem row150 : span allCredits 150 151 := singleCredit 150 rfl

theorem awardsFrom121 : span allCredits 121 151 :=
  (joinSpan (joinSpan (joinSpan (joinSpan row121 (joinSpan row122 row123)) (joinSpan (joinSpan row124 row125) (joinSpan row126 row127))) (joinSpan (joinSpan (joinSpan row128 row129) (joinSpan row130 row131)) (joinSpan (joinSpan row132 row133) (joinSpan row134 row135)))) (joinSpan (joinSpan (joinSpan row136 (joinSpan row137 row138)) (joinSpan (joinSpan row139 row140) (joinSpan row141 row142))) (joinSpan (joinSpan (joinSpan row143 row144) (joinSpan row145 row146)) (joinSpan (joinSpan row147 row148) (joinSpan row149 row150)))))

end Obligations.Audit.BookEarlySale
