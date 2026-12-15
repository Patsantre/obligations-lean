import Audit.BookClaimMixed
namespace Obligations.Audit.BookClaimMixedLedger
open BookClaimMixed BookClaimPartialLots
open BookClaimDivision BookClaimJournal
open BookClaimChannels (State legal finish)
open BookClaimCession (original direct Letter)
open BookPointLinks (Receipt paid)
open BookClaimPartial (start)
open BookClaimChannelsAccount (informed)
open PaymentAllocation (Amounts)
set_option maxHeartbeats 5000000

variable (buyer : String) (n : Letter) (b : Amounts) (a z : Nat)
variable (rs us : List Row) (xs ys : List Line)

def agrees (t : State) (ps : List Receipt) :=
  ∃ l, feasible buyer n (start buyer b.first a) ps z l ∧
    l.retained = t.held.first ∧ l.holderBalance = t.acquired ∧
    l.remaining = t.held.first + t.acquired ∧ l.otherUnapplied = 0

theorem ledger (le : a ≤ b.first) (p : follows b rs xs) (v : prior buyer n rs)
    (w : informed buyer n us) (q : legal (cut b a z xs) us ys) :
    agrees buyer n b a z (finish (cut b a z xs) us ys) (slips rs us xs ys) ↔ valid b a z xs := by
  obtain ⟨g,i,j,k⟩ := join buyer n b rs xs us ys p v w
  obtain ⟨r,s,_⟩ := BookClaimChannels.conservation _ _ _ q
  change _ = b.first-a+z-(sums xs).share.first at r
  change _ = a-z at s
  have equiv := BookClaimPartialLots.range buyer n (slips rs us xs ys) a z le
  constructor
  · rintro ⟨l,h,_⟩
    obtain ⟨_,_,lo,hi⟩ := equiv.mp ⟨l,h⟩
    rw [lower,j] at lo
    rw [upper,i,k] at hi
    exact ⟨by omega,by omega,by omega⟩
  rintro ⟨small,part,enough⟩
  obtain ⟨l,h⟩ := equiv.mpr ⟨g,by rw [k];omega,by rw [lower,j];omega,by rw [upper,i,k];omega⟩
  obtain ⟨x,y,u,_⟩ := BookClaimPartial.final _ _ _ _ _ _ ((iff_trace ..).mp h)
  rw [j] at x
  rw [k] at y
  change _ = b.first-a+z at x
  change _ = b.first-(b.first-a) at y
  rw [Nat.sub_sub_self le] at y
  have bal : l.retained + l.holderBalance = l.remaining := Nat.add_sub_of_le l.withinRemaining
  exact ⟨l,h,by omega,by omega,by omega,u⟩

def totals :=
  let t := finish (cut b a z xs) us ys
  t.held.first + t.acquired + ((sums xs).share.first + (sums ys).share.first) = b.first ∧
  t.held.second + ((sums xs).share.second + (sums ys).share.second) = b.second ∧
  t.held.first + t.acquired + paid original (slips rs us xs ys) +
    paid direct (slips rs us xs ys) = b.first ∧
  (sums xs).share.total + (sums ys).share.total + (sums xs).spare + (sums ys).spare =
    incoming rs + incoming us

theorem balance (le : a ≤ b.first) (p : follows b rs xs) (v : prior buyer n rs)
    (w : informed buyer n us) (q : legal (cut b a z xs) us ys) (h : valid b a z xs) :
    totals b a z rs us xs ys := by
  obtain ⟨_,_,j,k⟩ := join buyer n b rs xs us ys p v w
  obtain ⟨_,d,e⟩ := conservation _ _ _ p
  obtain ⟨r,s,f,g,i⟩ := BookClaimChannels.conservation _ _ _ q
  change _ = b.first-a+z-(sums xs).share.first at r
  change _ = a-z at s
  change _ = (final b xs).second at f
  obtain ⟨_,y,u⟩ := h
  unfold totals PaymentAllocation.Amounts.total
  unfold PaymentAllocation.Amounts.total at e
  exact ⟨by omega,by omega,by omega,by omega⟩

end Obligations.Audit.BookClaimMixedLedger
