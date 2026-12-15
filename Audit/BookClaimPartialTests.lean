import Audit.BookClaimPartialJoint
namespace Obligations.Audit.BookClaimPartialTests
open BookClaimPartialJoint BookClaimPrecision
open BookClaimCessionTests (buyer msg receipts lines)
open BookClaimExposure (paid paid105)
open BookSameData (bill)
open BookEditionsTests (points)
open BookPointLinks (sample)
set_option maxHeartbeats 8000000
set_option maxRecDepth 8192

def full (z : Nat) := result paid buyer 1 lines (receipts buyer) msg 28 29 280 z false
def slips := [sample 1 1131 11 11,sample 2 29 12 12]
def unpaid (z : Nat) := result splitCase buyer 39 shares slips msg 1 3 3770 z false

theorem unique (z : Nat) : full z ↔ z = 19 := by
  constructor
  · intro v
    have h := forced _ _ _ _ _ _ _ _ _ _ _ v rfl
    change 261 + z = 280 at h
    omega
  rintro rfl
  have h : base bill [] points paid true [] buyer 1 lines (receipts buyer) :=
    ⟨(BookClaimFrameFamily.family105 ..).mpr ⟨paid105,by simp⟩,by decide,by decide,by decide,
     (BookClaimJournal.run_iff ..).mp rfl,rfl⟩
  apply (criterion _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ h).mpr
  refine ⟨by decide,⟨?_,by decide,by decide,by decide⟩,by decide⟩
  intro r u
  simp only [receipts,List.mem_cons,List.not_mem_nil,or_false] at u
  rcases u with rfl|rfl <;> rfl

theorem many (z : Nat) : unpaid z ↔ z ≤ 1131 := by
  have h : base bill [] points splitCase false [] buyer 39 shares slips :=
    ⟨(BookClaimFrameFamily.family105 ..).mpr ⟨BookClaimPrecision.witness105.1,by simp⟩,
      by decide,by decide,by decide,BookClaimPrecision.witness105.2.2.1,rfl⟩
  unfold unpaid
  rw [criterion _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ h]
  constructor
  · exact fun u => u.2.1.2.2.2
  intro le
  refine ⟨by decide,⟨?_,by decide,Nat.zero_le _,le⟩,by decide⟩
  intro r u
  simp only [slips,List.mem_cons,List.not_mem_nil,or_false] at u
  rcases u with rfl|rfl <;> rfl

theorem witness105 :
    (∀ z, full z ↔ z = 19) ∧ (∀ z, unpaid z ↔ z ≤ 1131) ∧
    BookPortion.part.divide 10 true false = .error .fractionalUnit :=
  ⟨unique,many,BookPortion.boundaries.1⟩

end Obligations.Audit.BookClaimPartialTests
