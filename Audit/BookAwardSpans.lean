import Audit.BookAwardFrom1
import Audit.BookAwardFrom31
import Audit.BookAwardFrom61
import Audit.BookAwardFrom91
import Audit.BookAwardFrom121
import Audit.BookAwardFrom151
import Audit.BookAwardFrom181
import Audit.BookAwardFrom211
import Audit.BookAwardFrom241
import Audit.BookAwardFrom271
import Audit.BookAwardFrom301
import Audit.BookAwardFrom331
import Audit.BookAwardFrom361
import Audit.BookAwardFrom391
import Audit.BookAwardFrom421
import Audit.BookAwardFrom451
import Audit.BookAwardFrom481
import Audit.BookAwardFrom511
import Audit.BookAwardFrom541
import Audit.BookAwardFrom571
namespace Obligations.Audit.BookEarlySale
open Surety BookFill BookFill.ChargeTests ClaimTransfer
set_option maxRecDepth 12288
set_option maxHeartbeats 8000000

theorem everyCredit : span allCredits 1 601 :=
  (joinSpan (joinSpan (joinSpan (joinSpan awardsFrom1 awardsFrom31) (joinSpan awardsFrom61 (joinSpan awardsFrom91 awardsFrom121))) (joinSpan (joinSpan awardsFrom151 awardsFrom181) (joinSpan awardsFrom211 (joinSpan awardsFrom241 awardsFrom271)))) (joinSpan (joinSpan (joinSpan awardsFrom301 awardsFrom331) (joinSpan awardsFrom361 (joinSpan awardsFrom391 awardsFrom421))) (joinSpan (joinSpan awardsFrom451 awardsFrom481) (joinSpan awardsFrom511 (joinSpan awardsFrom541 awardsFrom571)))))

end Obligations.Audit.BookEarlySale
