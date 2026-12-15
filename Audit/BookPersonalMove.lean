import Audit.BookCostsTests
namespace Obligations.Audit.BookPersonal
open ClaimTransfer
variable {K P I : Type} [DecidableEq K] [DecidableEq P]

variable (f : File K P I) (s : Account K P f.claim.quantity)
def reason : Finding :=
  let m := f.proposal.move
  if m.right != f.claim.id || m.debtor != f.claim.debtor || m.fromParty != f.claim.creditor ||
      m.fromParty = m.toParty then .wrongRight
  else if s.remaining = 0 then .noExistingBalance
  else .personal

theorem classified (h : f.claim.character ≠ .ordinary) (t : Terms) :
    f.proposal.atTime {f.claim with quantity := s.remaining} t f.proposal.move.effective =
      .ok (reason f s) := by
  simp [Proposal.atTime, h, reason, Surety.Moment.before]
  repeat' first | rfl | split

theorem unchanged (h : f.claim.character ≠ .ordinary) :
    f.move s = .ok {s with finding := reason f s, notifiedPortion := .ok (0,0)} := by
  have a : (reason f s).passes = false := by simp only [reason]; repeat' first | rfl | split
  have b : (reason f s).protectsAssignorNotice = false := by simp only [reason]; repeat' first | rfl | split
  simp [File.move, classified f s h, a,b,bind,Except.bind]
  rfl

end Obligations.Audit.BookPersonal
