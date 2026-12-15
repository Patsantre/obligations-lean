import Audit.BookProceedsInterval
namespace Obligations.Audit.BookEarlySale
open Surety BookFill BookFill.ChargeTests
set_option maxRecDepth 12288
set_option maxHeartbeats 8000000

private theorem chunkPosition0 : span testPosition 0 25 :=
  checkedSpan testPosition 0 25 rfl

private theorem chunkPosition25 : span testPosition 25 50 :=
  checkedSpan testPosition 25 25 rfl

private theorem chunkPosition50 : span testPosition 50 75 :=
  checkedSpan testPosition 50 25 rfl

private theorem chunkPosition75 : span testPosition 75 100 :=
  checkedSpan testPosition 75 25 rfl

private theorem chunkPosition100 : span testPosition 100 125 :=
  checkedSpan testPosition 100 25 rfl

private theorem chunkPosition125 : span testPosition 125 150 :=
  checkedSpan testPosition 125 25 rfl

private theorem chunkPosition150 : span testPosition 150 175 :=
  checkedSpan testPosition 150 25 rfl

private theorem chunkPosition175 : span testPosition 175 200 :=
  checkedSpan testPosition 175 25 rfl

theorem allPositionLow : span testPosition 0 200 :=
  (joinSpan (joinSpan (joinSpan chunkPosition0
    chunkPosition25)
    (joinSpan chunkPosition50
    chunkPosition75))
    (joinSpan (joinSpan chunkPosition100
    chunkPosition125)
    (joinSpan chunkPosition150
    chunkPosition175)))

end Obligations.Audit.BookEarlySale
