import Audit.BookRecoupDamage
namespace Obligations.Audit.BookRecoup
open BookBeneficiary
open BookExpenseLink (recourse evidence)
open BookUnified (burden contribution ledger105)
open BookBankGap (actual)
open BookAuthorArchive (Journal Queries asks)
open BookCoercion (Reading)
open IndependentGuarantee.BeneficiaryLiability (Causation)
set_option maxRecDepth 8192
set_option maxHeartbeats 3600000

open BookExpenseLink (extra together)
variable (mode : Reading) (date : Bool) (d : Int) (court : Nat) (q : Journal → Nat → Prop)
    (xs : List Point) (x : Nat) (c : Causation) (cs : List Credit) (u v : Nat)

def combined :=
  ∃ e, extra x c = some e ∧
    BookExpenseLink.atDate mode date d court q x c d.toNat (burden d + e) ∧
    BookBridge.funded .full [] (BookUnified.dossier xs d) contribution 0 ∧
    (∀ a ∈ xs, a.reimbursed ≤ contribution) ∧
    viable xs d cs e ∧ residual d.toNat (burden d) e cs u v

theorem exact105 :
    combined mode date d court q xs x c cs u v ↔
    ∃ e, extra x c = some e ∧
      together mode date d court q xs x c d.toNat (burden d + e) ∧
      test xs d cs e = true ∧ residual d.toNat (burden d) e cs u v := by
  constructor
  · rintro ⟨e,h,a,funded,early,ok,net⟩
    refine ⟨e,h,⟨a,funded,early,?_⟩,(run_iff xs d cs e early).mpr ok,net⟩
    obtain ⟨_,_,f,law,atEnd,_⟩ := ok
    exact ⟨f,law,atEnd⟩
  rintro ⟨e,h,⟨a,funded,early,_⟩,pass,net⟩
  exact ⟨e,h,a,funded,early,(run_iff xs d cs e early).mp pass,net⟩

theorem conserved (h : combined mode date d court q xs x c cs u v) :
    let z := last start cs
    ∃ e, extra x c = some e ∧ u + z.bank = d.toNat ∧
      v + z.principal + z.expense = burden d + e ∧
      u + v + z.bank + z.principal + z.expense = 50 + e := by
  obtain ⟨e,cost,archive,_,_,ok,net⟩ := h
  have bound := ((BookAuthorArchive.dated_iff ..).mp
    ((BookExpenseLink.atDate_iff ..).mp archive).1).1
  have limits := final_limits xs d cs e ok
  have sums := (amounts ..).mp net
  have hd : (d.toNat : Int) = d := Int.toNat_of_nonneg bound.1
  have hp : (burden d : Int) = 50-d := Int.toNat_of_nonneg (by omega)
  exact ⟨e,cost,by omega⟩

def check (qs : Queries) :=
  match extra x c with
  | none => false
  | some e =>
    let z := last start cs
    BookExpenseLink.check mode date d court qs xs x c d.toNat (burden d + e) &&
      (test xs d cs e && decide (u = d.toNat-z.bank ∧ v = burden d-z.principal + (e-z.expense)))

theorem check_exact (qs : Queries) :
    check mode date d court xs x c cs u v qs = true ↔
      combined mode date d court (asks qs) xs x c cs u v := by
  rw [exact105,check]
  cases extra x c
  · simp
  simp [BookExpenseLink.check_exact,amounts]

end Obligations.Audit.BookRecoup
