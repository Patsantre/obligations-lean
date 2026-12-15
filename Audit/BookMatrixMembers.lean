import Audit.BookMatrixReceipts
namespace Obligations.Audit.BookMatrix
open PluralObligation
variable {n m : Nat}

variable {face : Nat} (d : Division n face)

theorem equal_iff (n face : Nat) :
    (∃ shares, Division.equal? n face = some shares) ↔ n ∣ face := by
  unfold Division.equal?
  simp only [sumConstant]
  split
  · rename_i h
    exact iff_of_true ⟨_,rfl⟩ ⟨_,h.symm⟩
  rename_i h
  exact iff_of_false (by simp) (fun g => h (Nat.mul_div_cancel' g))

theorem debtor (i j : Fin n) (paid : Nat) :
    let a := (Account.start (.severalDebtors d)).post i paid
    a.claimAmount j = d.amount j - (if j = i then paid else 0) ∧
    a.remaining = face - min paid (d.amount i) := by
  have cap : d.amount i ≤ face := Nat.le_trans (le_total d.amount i) (Nat.le_of_eq d.covers)
  by_cases same : i = j
  · subst j
    simp [Account.start,Account.post,Account.creditable,Account.remaining,Account.claimAmount,
      Account.attributed,Account.received,Nat.min_eq_left cap]
    omega
  simp [Account.start,Account.post,Account.creditable,Account.remaining,Account.claimAmount,
    Account.attributed,Account.received,Nat.min_eq_left cap,same,Ne.symm same]

theorem creditor {P : Type} [DecidableEq P] (people : Parties P n)
    (i j : Fin n) (who : P) (auth : ProperRecipient.Authority) (paid : Nat) :
    let a := (Account.start (.severalCreditors d)).handTo people i who auth paid
    let binds := who = people.member i ∨ auth.bindsCreditor = true
    a.claimAmount j = d.amount j - (if j = i ∧ binds then paid else 0) ∧
    a.remaining = face - (if binds then min paid (d.amount i) else 0) := by
  have cap : d.amount i ≤ face := Nat.le_trans (le_total d.amount i) (Nat.le_of_eq d.covers)
  by_cases binds : who = people.member i ∨ auth.bindsCreditor = true
  · by_cases same : i = j
    · subst j
      simp only [Account.handTo,if_pos binds,Account.start,Account.post,Account.creditable,Account.remaining,
        Account.claimAmount,Account.attributed,Account.received,List.foldr,Nat.min_eq_left cap]
      simp [binds,Nat.min_eq_left cap]
      omega
    simp [Account.handTo,binds,Account.start,Account.post,Account.creditable,Account.remaining,
      Account.claimAmount,Account.attributed,Account.received,Nat.min_eq_left cap,same,Ne.symm same]
  simp [Account.handTo,binds,Account.start,Account.remaining,Account.claimAmount,
    Account.attributed,Account.received]

end Obligations.Audit.BookMatrix
