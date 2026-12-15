import Audit.BookVersionsLaw
namespace Obligations.Audit.BookFill.Versions.Tests
open Consistency Composition BookReadings BookChronology Identity Documents
open ChargeTests BookSanctionTests Origin
set_option maxHeartbeats 90000
set_option maxRecDepth 8192


variable (n : Pending) (first last : Observed)

theorem fullyLinked (next : Bool → Source String sarbash)
    (frame : ∀ i, Preserved (records n first last i) (next i))
    (ok : JointlyRealizable (combined next)) : oneLaw next := by
  obtain ⟨court,part⟩ := (simultaneous_revisions next).mp ok
  have key (i j) : courtRef (next i) = courtRef (next j) := by
    rw [(frame i).ref,(frame j).ref]
    have e (k) : courtRef (records n first last k) = courtRef (records n first last true) := by
      cases k
      · exact matching n first last
      · exact Eq.refl (courtRef (records n first last true))
    exact (e i).trans (e j).symm
  have ref (i j) : bankKey (next i).bank = bankKey (next j).bank := by
    rw [(frame i).bank,(frame j).bank]
    have e (k) : bankKey (records n first last k).bank =
        bankKey (⟨BookCashBankTests.L BookCashBankTests.over,"кандидат",BookCashBankTests.rates,
          BookCashBankTests.award2,BookCashBankTests.check2,50,none,by decide,by intro _ h; contradiction⟩ : BankSource String) := by
      cases k <;> rfl
    exact (e i).trans (e j).symm
  apply (law_exact next).mpr
  exact ⟨fun i j e => court i j ⟨congrArg Prod.fst (key i j),e⟩,
    fun i j a b e => part i j a b (Prod.ext (ref i j) e)⟩

theorem frozen_exact :
    quick n.val first.val last.val = true ↔ oneLaw (records n first last) := by
  rw [quick_eq,run_exact]
  exact ⟨fullyLinked n first last _ (fun i => unchanged_frame _),law_implies_combined _⟩

theorem flexible_exact (locked : Bool) :
    tryRevision locked n.val first.val last.val = true ↔
      reconciled (records n first last) (fun _ => locked = true) := by
  rw [tryRevision_exact]
  constructor
  · rintro ⟨next,h⟩
    exact ⟨next,h,fullyLinked n first last next h.1 h.2.2.2⟩
  rintro ⟨next,h,_⟩
  exact ⟨next,h⟩

end Obligations.Audit.BookFill.Versions.Tests

