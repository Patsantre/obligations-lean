import Audit.BookAwardEvidence
namespace Obligations.Audit.BookEarlySale
open Surety BookFill BookFill.ChargeTests ClaimTransfer
set_option maxRecDepth 12288
set_option maxHeartbeats 8000000

private theorem row1 : span checkEvidence 1 11 := checkedSpan checkEvidence 1 10 rfl

private theorem row11 : span checkEvidence 11 21 := checkedSpan checkEvidence 11 10 rfl

private theorem row21 : span checkEvidence 21 31 := checkedSpan checkEvidence 21 10 rfl

private theorem row31 : span checkEvidence 31 41 := checkedSpan checkEvidence 31 10 rfl

private theorem row41 : span checkEvidence 41 51 := checkedSpan checkEvidence 41 10 rfl

private theorem row51 : span checkEvidence 51 61 := checkedSpan checkEvidence 51 10 rfl

private theorem row61 : span checkEvidence 61 71 := checkedSpan checkEvidence 61 10 rfl

private theorem row71 : span checkEvidence 71 81 := checkedSpan checkEvidence 71 10 rfl

private theorem row81 : span checkEvidence 81 91 := checkedSpan checkEvidence 81 10 rfl

private theorem row91 : span checkEvidence 91 101 := checkedSpan checkEvidence 91 10 rfl

private theorem row101 : span checkEvidence 101 111 := checkedSpan checkEvidence 101 10 rfl

private theorem row111 : span checkEvidence 111 121 := checkedSpan checkEvidence 111 10 rfl

private theorem row121 : span checkEvidence 121 131 := checkedSpan checkEvidence 121 10 rfl

private theorem row131 : span checkEvidence 131 141 := checkedSpan checkEvidence 131 10 rfl

private theorem row141 : span checkEvidence 141 151 := checkedSpan checkEvidence 141 10 rfl

theorem proofFrom1 : span checkEvidence 1 151 :=
  (joinSpan (joinSpan (joinSpan row1 (joinSpan row11 row21)) (joinSpan (joinSpan row31 row41) (joinSpan row51 row61))) (joinSpan (joinSpan (joinSpan row71 row81) (joinSpan row91 row101)) (joinSpan (joinSpan row111 row121) (joinSpan row131 row141))))

end Obligations.Audit.BookEarlySale
