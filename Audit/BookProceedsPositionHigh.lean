import Audit.BookProceedsInterval
namespace Obligations.Audit.BookEarlySale
open Surety BookFill BookFill.ChargeTests
set_option maxRecDepth 12288
set_option maxHeartbeats 8000000

private theorem chunkPosition600 : span testPosition 600 625 :=
  checkedSpan testPosition 600 25 rfl

private theorem chunkPosition625 : span testPosition 625 650 :=
  checkedSpan testPosition 625 25 rfl

private theorem chunkPosition650 : span testPosition 650 675 :=
  checkedSpan testPosition 650 25 rfl

private theorem chunkPosition675 : span testPosition 675 700 :=
  checkedSpan testPosition 675 25 rfl

private theorem chunkPosition700 : span testPosition 700 725 :=
  checkedSpan testPosition 700 25 rfl

private theorem chunkPosition725 : span testPosition 725 750 :=
  checkedSpan testPosition 725 25 rfl

private theorem chunkPosition750 : span testPosition 750 775 :=
  checkedSpan testPosition 750 25 rfl

private theorem chunkPosition775 : span testPosition 775 800 :=
  checkedSpan testPosition 775 25 rfl

theorem allPositionHigh : span testPosition 600 800 :=
  (joinSpan (joinSpan (joinSpan chunkPosition600
    chunkPosition625)
    (joinSpan chunkPosition650
    chunkPosition675))
    (joinSpan (joinSpan chunkPosition700
    chunkPosition725)
    (joinSpan chunkPosition750
    chunkPosition775)))

end Obligations.Audit.BookEarlySale
