import Audit.BookPaperCutsShared
namespace Obligations.Audit.BookPaperCuts
open ClaimTransfer ClaimTransfer.Defences
open BookAssetCuts BookCessionPapers
open Surety (Moment)
set_option maxHeartbeats 6000000
set_option maxRecDepth 8192
set_option quotPrecheck false
open PersonalLiquidationConsistency (Sequence)
variable (part objected intact yes : Bool) (seq : Sequence)
variable (b : Bool) (n d : Nat) (xs : Sheets) (k : Nat) (ys ns : List Nat)

local notation "At" => BookPaperCuts.shared part objected intact yes seq
local notation "AnyCase" => BookPaperCuts.joint part objected intact yes seq

theorem examples105 :
    AnyCase 1 1 [] 2 [3] [] ∧ AnyCase 1 1 [] 2 [] [4] ∧
    ¬ AnyCase 1 1 [] 2 [3] [4] ∧
    AnyCase 2 2 [original,message] 0 [2,4] [5] ∧
    ¬ AnyCase 1 2 [original,message] 0 [2] [5] ∧
    At true 1 1 [original] 1 [2] [3] ∧ At false 1 1 [original] 1 [4] [5] := by
  simp only [← joint105,← decision105]
  decide

theorem finished105 (h : At b n d xs k ys ns) :
    k = 0 ↔ xs.any (fun r => r.fulfils buy 2 doc last) = true ∧
      xs.any (fun r => r.fulfils buy 2 info last) = true := by
  have eq := ((limits105 ..).mp h).2.2.1
  rw [← cleared b,(continued b).2.2 xs,← eq]
  cases pending xs <;> simp

def pieces (b : Bool) :=
  ((inventory []).outstanding (half b) last).map fun os =>
    os.map fun o => match o.content with
      | .perform act => (o.debtor,o.creditor,act.quantity)
      | .refrain _ => (0,0,0)

theorem half105 :
    BookEarnestCuts.shared part objected intact yes seq false true 0 26 ∧
    amounts (half b) = .ok (13,13,[13,13]) ∧
    pieces b = .ok [(2,4,13),(2,4,13)] ∧
    assess (half b) (ground 2) 2 last = .ok .noTitle ∧
    observed (half b) .retained 2 (ground 5) = .ok .own ∧
    observed (half b) .assigned 5 (ground 5) = .ok .laterGround := by
  refine ⟨(BookEarnestCuts.examples105 part objected intact yes seq).2.2.1,
    (divided b).2.2.1,?_,(divided b).2.2.2.2.2.1,(retained b).1,(retained b).2.1⟩
  cases b <;> rfl

theorem boundary105 (v : Nat) :
    (accepts b n d xs k ys ns = true ↔ At b n d xs k ys ns) ∧
    (At b n d xs k ys ns → (advice b (tick 5)).map Prod.fst = .ok v →
      ∀ f j, At f n d xs j ys ns → (advice f (tick 5)).map Prod.fst = .ok v →
        f = b ∧ j = k) ∧
    (At b n d xs k ys ns → (k = 0 ↔
      xs.any (fun r => r.fulfils buy 2 doc last) = true ∧
      xs.any (fun r => r.fulfils buy 2 info last) = true)) ∧
    ¬ AnyCase 1 1 [] 2 [3] [4] ∧
    amounts (splitChain b) = .error .fractionalUnit ∧
    pieces b = .ok [(2,4,13),(2,4,13)] ∧
    pending [sheet doc 5 (tick 7),message] = [duty firstStep doc] ∧
    assess (chain false) (ground 4) 5 last = .ok .preserved ∧
    assess (later false) (ground 4) 5 last = .error .reasonableTime := by
  exact ⟨decision105 ..,unique105 part objected intact yes seq b n d xs k ys ns v,
    finished105 part objected intact yes seq b n d xs k ys ns,
    (examples105 part objected intact yes seq).2.2.1,(divided b).2.1,
    (half105 part objected intact yes seq b).2.2.1,copies.2.2.2.1,
    controls.2.2.1,controls.2.2.2.2⟩

end Obligations.Audit.BookPaperCuts
