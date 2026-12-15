import Audit.BookProceedsInterval
namespace Obligations.Audit.BookEarlySale
open Surety BookFill BookFill.ChargeTests
set_option maxRecDepth 12288
set_option maxHeartbeats 8000000

private theorem chunkPosition800 : span testPosition 800 825 :=
  checkedSpan testPosition 800 25 rfl

private theorem chunkPosition825 : span testPosition 825 850 :=
  checkedSpan testPosition 825 25 rfl

private theorem chunkPosition850 : span testPosition 850 875 :=
  checkedSpan testPosition 850 25 rfl

private theorem chunkPosition875 : span testPosition 875 900 :=
  checkedSpan testPosition 875 25 rfl

private theorem chunkPosition900 : span testPosition 900 925 :=
  checkedSpan testPosition 900 25 rfl

private theorem chunkPosition925 : span testPosition 925 950 :=
  checkedSpan testPosition 925 25 rfl

private theorem chunkPosition950 : span testPosition 950 975 :=
  checkedSpan testPosition 950 25 rfl

private theorem chunkPosition975 : span testPosition 975 1000 :=
  checkedSpan testPosition 975 25 rfl

private theorem chunkPosition1000 : span testPosition 1000 1001 :=
  checkedSpan testPosition 1000 1 rfl

theorem allPositionFull : span testPosition 800 1001 :=
  (joinSpan (joinSpan (joinSpan chunkPosition800
    chunkPosition825)
    (joinSpan chunkPosition850
    chunkPosition875))
    (joinSpan (joinSpan chunkPosition900
    chunkPosition925)
    (joinSpan chunkPosition950
    (joinSpan chunkPosition975
    chunkPosition1000))))

end Obligations.Audit.BookEarlySale
