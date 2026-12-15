import Audit.BookClaimCessionJoint
namespace Obligations.Audit.BookClaimCessionTests
open BookClaimCession BookClaimCessionJoint BookClaimCessionLedger
open BookClaimExposure (paid)
open BookClaimFrameFamily (family)
open BookSameData (bill)
open BookEditionsTests (points)
open BookUnified (ledger105)
open BookPointLinks (sample)
set_option maxRecDepth 8192
set_option maxHeartbeats 8000000

def buyer := "новый кредитор"
def msg := BookLetters.msg (deal buyer) 12 true
def stranger := {msg with sender := "посторонний"}
def lines : List BookClaimDivision.Line := [⟨⟨29,10⟩,0⟩,⟨⟨261,90⟩,0⟩]
def receipts (p : String) := [sample 1 29 11 11,{sample 2 261 12 12 with recipient := p}]
def ok (n : Letter) (p : String) :=
  scenario bill [] points paid true [] buyer n 1 lines (receipts p)

theorem base (n : Letter) (p : String) (h : instructed buyer n (receipts p)) : ok n p := by
  refine ⟨(BookClaimFrameFamily.family105 ..).mpr ⟨BookClaimExposure.paid105,by simp⟩,
    by decide,by decide,(BookClaimJournal.run_iff ..).mp rfl,rfl,h⟩

theorem witness105 :
    ok msg buyer ∧ outcome paid 1 lines (receipts buyer) 29 false ∧
    ¬ ok msg ledger105.beneficiary ∧
    ok stranger ledger105.beneficiary ∧ outcome paid 1 lines (receipts ledger105.beneficiary) 290 true := by
  have a : ok msg buyer := by
    apply base
    intro r h
    simp only [receipts,List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with rfl|rfl
    · rfl
    exact notified buyer msg _ rfl
  have b : ok stranger ledger105.beneficiary := by
    apply base
    intro r h
    rw [unrelated buyer stranger _ (by decide) (by decide)]
    simp only [receipts,List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with rfl|rfl <;> rfl
  refine ⟨a,(classify _ _ _ _ _ _ _ _ _ _ _ a 29 false).mpr (by decide),?_,b,
    (classify _ _ _ _ _ _ _ _ _ _ _ b 290 true).mpr (by decide)⟩
  exact reject _ _ _ _ _ _ _ _ _ _ _ (t := ⟨12,0⟩) rfl (sample 2 261 12 12)
    (by simp [receipts,sample]) rfl (by decide)

end Obligations.Audit.BookClaimCessionTests
