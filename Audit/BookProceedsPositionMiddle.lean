import Audit.BookProceedsInterval
namespace Obligations.Audit.BookEarlySale
open Surety BookFill BookFill.ChargeTests
set_option maxRecDepth 12288
set_option maxHeartbeats 8000000

private theorem chunkPosition400 : span testPosition 400 425 :=
  checkedSpan testPosition 400 25 rfl

private theorem chunkPosition425 : span testPosition 425 450 :=
  checkedSpan testPosition 425 25 rfl

private theorem chunkPosition450 : span testPosition 450 475 :=
  checkedSpan testPosition 450 25 rfl

private theorem chunkPosition475 : span testPosition 475 500 :=
  checkedSpan testPosition 475 25 rfl

private theorem chunkPosition500 : span testPosition 500 525 :=
  checkedSpan testPosition 500 25 rfl

private theorem chunkPosition525 : span testPosition 525 550 :=
  checkedSpan testPosition 525 25 rfl

private theorem chunkPosition550 : span testPosition 550 575 :=
  checkedSpan testPosition 550 25 rfl

private theorem chunkPosition575 : span testPosition 575 600 :=
  checkedSpan testPosition 575 25 rfl

theorem allPositionMiddle : span testPosition 400 600 :=
  (joinSpan (joinSpan (joinSpan chunkPosition400
    chunkPosition425)
    (joinSpan chunkPosition450
    chunkPosition475))
    (joinSpan (joinSpan chunkPosition500
    chunkPosition525)
    (joinSpan chunkPosition550
    chunkPosition575)))

end Obligations.Audit.BookEarlySale
