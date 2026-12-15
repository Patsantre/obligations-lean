import Audit.BookClaimChannelsJoint
namespace Obligations.Audit.BookClaimChannelsTests
open BookClaimChannelsJoint BookClaimChannels
open BookClaimCessionTests (buyer lines)
open BookClaimExposure (paid paid105)
open BookSameData (bill)
open BookEditionsTests (points)
open BookUnified (ledger105)
open BookClaimRecipients (Payee)
open BookClaimDivision (Line)
open BookClaimTwoJoint (actual)
set_option maxRecDepth 8192
set_option maxHeartbeats 9000000

def letter := BookLetters.msg (BookClaimCession.deal buyer) 11 true
def later : Payee := BookClaimTwoTests.pay
def sooner : Payee := fun t => if t.day = 11 then buyer else ledger105.beneficiary
def short : List Line := [⟨⟨9,30⟩,0⟩,⟨⟨260,0⟩,91⟩]
def full : List Line := [⟨⟨39,0⟩,0⟩,⟨⟨251,100⟩,0⟩]

theorem valid (p : Nat) (f : Payee) (a : 0 < p) (b : p < 290)
    (v : f = later ∨ f = sooner) :
    input paid 1 p buyer letter f p 290 bill [] points true [] := by
  refine ⟨(BookClaimFrameFamily.family105 ..).mpr ⟨paid105,by simp⟩,by decide,by decide,by decide,
    (BookClaimPartialJoint.share ..).mpr ⟨a,b,by decide,Nat.le_of_lt b,Nat.mul_comm 290 p⟩,?_⟩
  intro r u
  change r ∈ [_,_] at u
  simp only [List.mem_cons,List.not_mem_nil,or_false] at u
  rcases u with rfl|rfl <;> rcases v with rfl|rfl <;>
    exact ⟨rfl,by first | exact .inl rfl | exact .inr rfl⟩

def outcome (p : Nat) (f : Payee) (ls : List Line) (closed : Bool) :=
  result paid 1 p buyer letter f ls 0 closed false

theorem witness105 :
    BookClaimPrecision.joint bill [] points paid true ∧
    ¬ outcome 260 later lines true ∧ outcome 260 later short false ∧
    (finish (initial paid 1 260) (actual paid later 1) short).held = ⟨21,70⟩ ∧
    outcome 39 sooner full true := by
  have a := valid 260 later (by decide) (by decide) (.inl rfl)
  have b := valid 39 sooner (by decide) (by decide) (.inr rfl)
  refine ⟨paid105,?_,?_,rfl,?_⟩
  · intro h
    have eq := ((criterion _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ a).mp h).1
    change Except.ok short = Except.ok lines at eq
    exact (by decide : short ≠ lines) (Except.ok.inj eq)
  · exact (criterion _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ a).mpr ⟨rfl,rfl,rfl,rfl⟩
  · exact (criterion _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ b).mpr ⟨rfl,rfl,rfl,rfl⟩

end Obligations.Audit.BookClaimChannelsTests
