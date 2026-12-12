import Audit.SettlementPool

namespace Obligations.Audit.SettlementTransfer
open Consistency SettlementPool SettlementSecurity MultipleSureties Surety Security
open PaymentSuretyConsistency RecipientPayment
open PaymentSuretyBook (History Outcome)

variable {I K P : Type} [DecidableEq I] [DecidableEq K] [DecidableEq P]
  (cs : I → Cover K P) (day : Nat)

/-- Общий журнал капитала и отдельный список возвратов каждому поручителю. -/
def view (f : RecoveryFile K P) (i : I) (returns : List AmountOnDay) :=
  {f with terms := (cs i).terms, returnedToSurety := returns}

def write (f : RecoveryFile K P) : List (Row I) → RecoveryFile K P
  | [] => f
  | r :: rs => write {f with journal := f.journal ++
      [⟨f.loan.id,day,.principal,r.credit,some (cs r.payment.payer).terms.id⟩]} rs

theorem sameLoan (f : RecoveryFile K P) (rs : List (Row I)) :
    (write cs day f rs).loan = f.loan := by
  induction rs generalizing f with
  | nil => rfl
  | cons r rs ih => rw [write,ih]

theorem priorCut (f : RecoveryFile K P) (rs : List (Row I)) (cut : Nat) (early : cut < day) :
    principal (write cs day f rs) cut = principal f cut ∧
    ∀ i returns, (view cs (write cs day f rs) i returns).paid cut = (view cs f i returns).paid cut := by
  induction rs generalizing f with
  | nil => exact ⟨rfl,fun _ _ => rfl⟩
  | cons r rs ih =>
    rw [write]
    refine ⟨(ih _).1.trans ?_,?_⟩
    · have eq := (surety_principal_transfer {f with terms := (cs r.payment.payer).terms}
        day cut r.credit).1
      rw [if_neg (Nat.not_le_of_lt early),Nat.sub_zero] at eq
      exact eq
    · intro i returns
      rw [(ih _).2]
      simp [view,RecoveryFile.paid,received,List.foldl_append,Nat.not_le_of_lt early]

theorem reduced (f : RecoveryFile K P) (rs : List (Row I)) :
    principal (write cs day f rs) day = principal f day - total Row.credit rs := by
  induction rs generalizing f with
  | nil => rfl
  | cons r rs ih =>
    rw [write,ih,total]
    have eq := (surety_principal_transfer {f with terms := (cs r.payment.payer).terms}
      day day r.credit).1
    rw [if_pos (Nat.le_refl day)] at eq
    rw [← Nat.sub_sub]
    exact congrArg (fun z => z - total Row.credit rs) eq

theorem attributedThrough (cut : Nat) (le : day ≤ cut) (unique : ∀ i j, (cs j).terms.id = (cs i).terms.id → j = i)
    (f : RecoveryFile K P) (rs : List (Row I)) (i : I) (returns : List AmountOnDay) :
    (view cs (write cs day f rs) i returns).paid cut =
      (view cs f i returns).paid cut + paid rs i := by
  induction rs generalizing f with
  | nil => rfl
  | cons r rs ih =>
    rw [write,ih]
    have same : (cs r.payment.payer).terms.id = (cs i).terms.id ↔ r.payment.payer = i :=
      ⟨unique i _,fun e => by rw [e]⟩
    change _ = _ + ((if r.payment.payer = i then r.credit else 0) + paid rs i)
    simp [view,RecoveryFile.paid,received,List.foldl_append,le,same,Nat.add_assoc]
    split <;> simp [*,Nat.add_assoc]

theorem attributed (unique : ∀ i j, (cs j).terms.id = (cs i).terms.id → j = i)
    (f : RecoveryFile K P) (rs : List (Row I)) (i : I) (returns : List AmountOnDay) :
    (view cs (write cs day f rs) i returns).paid day =
      (view cs f i returns).paid day + paid rs i :=
  attributedThrough cs day day (Nat.le_refl _) unique f rs i returns

variable (a : Assessment (History K P) Unit) (ns : SettlementDocuments.Numbers)
  (ps : List (SettlementBook.Entry I)) (k : I → Nat) (loan : Outcome) (rs : List (Row I))

theorem separate (ok : Joint a ns ps cs k loan rs) (i : I)
    (returns : List AmountOnDay) (due : Nat) :
    let day := a.cut.day
    let f := posted a loan.entries
    let prior := view cs f i returns
    let after := view cs (write cs day f rs) i returns
    after.paid day = prior.paid day + paid rs i ∧
    after.unreimbursed day = prior.paid day + paid rs i - totalBy returns day ∧
    after.againstDebtor day due (.originalTerms 0) =
      .ok (Money.paymentDuty f.loan.debtor (cs i).terms.surety id
        (if due ≤ day then prior.paid day + paid rs i - totalBy returns day else 0)) := by
  intro day f prior after
  have limitsOk := ok.2.2.1
  have add := attributed cs day (fun j => (limitsOk j).2.2) f rs i returns
  have net : after.unreimbursed day = prior.paid day + paid rs i - totalBy returns day :=
    congrArg (fun x => x - totalBy returns day) add
  have contract := PaymentSuretyHearing.collectible_bounds {f with terms := (cs i).terms}
    day (cs i).demand (cs i).hearing (cs i).bounds.collectible (limitsOk i).2.1
  have eq : after.loan = f.loan := sameLoan cs day f rs
  refine ⟨add,net,?_⟩
  rw [RecoveryFile.principalAgainstDebtor after day due contract.1 (by rw [eq]; exact contract.2.1),
    eq,net]
  rfl

theorem conserved (is : List I) (roster : SettlementBook.Roster is)
    (ok : Joint a ns ps cs k loan rs) :
    let b := opening a loan.entries
    let f := write cs a.cut.day (posted a loan.entries) rs
    principal f a.cut.day = left b rs ∧
    principal f a.cut.day + SettlementBook.sum (paid rs) is = b := by
  intro b f
  have book : total Row.credit rs + left b rs = b := ok.2.2.2.2.1.1
  have eq : principal f a.cut.day = b - total Row.credit rs :=
    reduced cs _ _ _
  rw [eq,grouped is roster rs]
  omega

end Obligations.Audit.SettlementTransfer
