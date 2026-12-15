import Audit.BookAwardEvidence1
import Audit.BookAwardEvidence151
import Audit.BookAwardEvidence301
import Audit.BookAwardEvidence451
namespace Obligations.Audit.BookEarlySale
open Surety BookFill BookFill.ChargeTests ClaimTransfer
set_option maxRecDepth 12288
set_option maxHeartbeats 8000000

theorem everyReceipt : span checkEvidence 1 601 :=
  (joinSpan (joinSpan proofFrom1 proofFrom151) (joinSpan proofFrom301 proofFrom451))

end Obligations.Audit.BookEarlySale
