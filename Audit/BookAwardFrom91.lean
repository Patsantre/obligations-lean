import Audit.BookAwardRange
namespace Obligations.Audit.BookEarlySale
open Surety BookFill BookFill.ChargeTests ClaimTransfer
set_option maxRecDepth 12288
set_option maxHeartbeats 8000000

private theorem row91 : span allCredits 91 92 := singleCredit 91 rfl

private theorem row92 : span allCredits 92 93 := singleCredit 92 rfl

private theorem row93 : span allCredits 93 94 := singleCredit 93 rfl

private theorem row94 : span allCredits 94 95 := singleCredit 94 rfl

private theorem row95 : span allCredits 95 96 := singleCredit 95 rfl

private theorem row96 : span allCredits 96 97 := singleCredit 96 rfl

private theorem row97 : span allCredits 97 98 := singleCredit 97 rfl

private theorem row98 : span allCredits 98 99 := singleCredit 98 rfl

private theorem row99 : span allCredits 99 100 := singleCredit 99 rfl

private theorem row100 : span allCredits 100 101 := singleCredit 100 rfl

private theorem row101 : span allCredits 101 102 := singleCredit 101 rfl

private theorem row102 : span allCredits 102 103 := singleCredit 102 rfl

private theorem row103 : span allCredits 103 104 := singleCredit 103 rfl

private theorem row104 : span allCredits 104 105 := singleCredit 104 rfl

private theorem row105 : span allCredits 105 106 := singleCredit 105 rfl

private theorem row106 : span allCredits 106 107 := singleCredit 106 rfl

private theorem row107 : span allCredits 107 108 := singleCredit 107 rfl

private theorem row108 : span allCredits 108 109 := singleCredit 108 rfl

private theorem row109 : span allCredits 109 110 := singleCredit 109 rfl

private theorem row110 : span allCredits 110 111 := singleCredit 110 rfl

private theorem row111 : span allCredits 111 112 := singleCredit 111 rfl

private theorem row112 : span allCredits 112 113 := singleCredit 112 rfl

private theorem row113 : span allCredits 113 114 := singleCredit 113 rfl

private theorem row114 : span allCredits 114 115 := singleCredit 114 rfl

private theorem row115 : span allCredits 115 116 := singleCredit 115 rfl

private theorem row116 : span allCredits 116 117 := singleCredit 116 rfl

private theorem row117 : span allCredits 117 118 := singleCredit 117 rfl

private theorem row118 : span allCredits 118 119 := singleCredit 118 rfl

private theorem row119 : span allCredits 119 120 := singleCredit 119 rfl

private theorem row120 : span allCredits 120 121 := singleCredit 120 rfl

theorem awardsFrom91 : span allCredits 91 121 :=
  (joinSpan (joinSpan (joinSpan (joinSpan row91 (joinSpan row92 row93)) (joinSpan (joinSpan row94 row95) (joinSpan row96 row97))) (joinSpan (joinSpan (joinSpan row98 row99) (joinSpan row100 row101)) (joinSpan (joinSpan row102 row103) (joinSpan row104 row105)))) (joinSpan (joinSpan (joinSpan row106 (joinSpan row107 row108)) (joinSpan (joinSpan row109 row110) (joinSpan row111 row112))) (joinSpan (joinSpan (joinSpan row113 row114) (joinSpan row115 row116)) (joinSpan (joinSpan row117 row118) (joinSpan row119 row120)))))

end Obligations.Audit.BookEarlySale
