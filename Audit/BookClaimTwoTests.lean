import Audit.BookClaimTwoJoint
namespace Obligations.Audit.BookClaimTwoTests
open BookClaimHolders BookClaimRecipients BookClaimTwoJoint BookClaimCession
open BookClaimCessionTests (buyer lines msg)
open BookClaimExposure (paid)
open BookSameData (bill)
open BookEditionsTests (points)
open BookUnified (ledger105)
open ClaimTransfer
set_option maxRecDepth 8192
set_option maxHeartbeats 7000000

def delivery (day : Nat) := BookLetters.msg (second paid buyer) day true
def pay : Payee := fun t => if t.day < 12 then ledger105.beneficiary else buyer
def ok (day : Nat) (f : Payee) := ready paid buyer msg (delivery day) f 1 lines bill [] points true []

theorem asynchronous : ¬ ∃ f, ok 13 f := by
  rintro ⟨f,h⟩
  have u := (exists_iff paid buyer msg (delivery 13) (beforeRows paid 1)).mp ⟨f,h.2.2.2.2⟩
  let secondRow := BookClaimScale.magnify 1
    ⟨BookPointLinks.sample 2 351 12 12,BookClaimSeriesTests.equal⟩
  obtain ⟨p,a,b⟩ := u secondRow (List.mem_cons_of_mem _ (List.mem_cons_self ..))
  change some buyer = some p at a
  change some ledger105.beneficiary = some p at b
  exact (by decide : buyer ≠ ledger105.beneficiary) (Option.some.inj (a.trans b.symm))

def statute (ev : StatutoryEvent) (b : Bool) :=
  {second paid buyer with route := .byLaw ev b}

theorem compare (ev : StatutoryEvent) (a b : Bool) :
    owner ((statute ev b).atTime (right (other paid) 100) {} ⟨10,0⟩) buyer = some buyer ∧
    owner (finding "cession2" (other paid) buyer a b 100) buyer ≠ some buyer ↔
      a = false ∧ b = true := by
  rw [ne_eq,agreement _ _ _ _ _ _ (by decide) (by decide) ev]
  cases a <;> cases b <;> simp [Route.established] <;>
    first | rfl | exact (by decide : some ledger105.beneficiary ≠ some buyer)

theorem witness105 :
    (ok 12 pay ∧ result paid pay 1 lines 29 10 false) ∧
    ¬ (∃ f, ok 13 f) ∧
    ∀ ev a b, (owner ((statute ev b).atTime (right (other paid) 100) {} ⟨10,0⟩) buyer = some buyer ∧
      owner (finding "cession2" (other paid) buyer a b 100) buyer ≠ some buyer ↔
        a = false ∧ b = true) := by
  have h : ok 12 pay := by
    refine ⟨(BookClaimFrameFamily.family105 ..).mpr ⟨BookClaimExposure.paid105,by simp⟩,
      both buyer paid (by decide) (by decide) (by decide) (by decide),by decide,
      (BookClaimJournal.run_iff ..).mp rfl,?_⟩
    intro r u
    change r ∈ [_ , _] at u
    simp only [List.mem_cons,List.not_mem_nil,or_false] at u
    rcases u with rfl|rfl <;> exact ⟨rfl,rfl⟩
  exact ⟨⟨h,(criterion _ _ _ _ _ _ _ _ _ _ _ _ h 29 10 false).mpr (by decide)⟩,
    asynchronous,compare⟩

end Obligations.Audit.BookClaimTwoTests
