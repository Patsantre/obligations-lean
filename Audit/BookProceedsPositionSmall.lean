import Audit.BookProceedsInterval
namespace Obligations.Audit.BookEarlySale
open Surety BookFill BookFill.ChargeTests
set_option maxRecDepth 12288
set_option maxHeartbeats 8000000

private theorem chunkPosition200 : span testPosition 200 225 :=
  checkedSpan testPosition 200 25 rfl

private theorem chunkPosition225 : span testPosition 225 250 :=
  checkedSpan testPosition 225 25 rfl

private theorem chunkPosition250 : span testPosition 250 275 :=
  checkedSpan testPosition 250 25 rfl

private theorem chunkPosition275 : span testPosition 275 300 :=
  checkedSpan testPosition 275 25 rfl

private theorem chunkPosition300 : span testPosition 300 325 :=
  checkedSpan testPosition 300 25 rfl

private theorem chunkPosition325 : span testPosition 325 350 :=
  checkedSpan testPosition 325 25 rfl

private theorem chunkPosition350 : span testPosition 350 375 :=
  checkedSpan testPosition 350 25 rfl

private theorem chunkPosition375 : span testPosition 375 400 :=
  checkedSpan testPosition 375 25 rfl

theorem allPositionSmall : span testPosition 200 400 :=
  (joinSpan (joinSpan (joinSpan chunkPosition200
    chunkPosition225)
    (joinSpan chunkPosition250
    chunkPosition275))
    (joinSpan (joinSpan chunkPosition300
    chunkPosition325)
    (joinSpan chunkPosition350
    chunkPosition375)))

end Obligations.Audit.BookEarlySale
