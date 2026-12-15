import Audit.BookSubrogCutsRange
namespace Obligations.Audit.BookSubrogCuts
open Surety BookSubrogation
set_option maxHeartbeats 4500000
set_option maxRecDepth 8192
variable {K P : Type} [DecidableEq K] [DecidableEq P]

open BookSuretyCuts Security RecipientPayment
variable (b : Bond K P) (key : K) (debtor creditor : P) (day price : Nat)
  (rs : List AmountOnDay)

def before : RecoveryFile K P where
  terms := b.terms
  loan := ⟨key,debtor,creditor,0,price,[⟨1,price⟩],by simp,[]⟩
  journal := b.ledger
  returnedToSurety := rs

variable (principalPart penalty damages p : Nat)

def gross := price + penalty + damages

def entry (part : Component) (amount : Nat) : Receipt K :=
  ⟨key,day,part,amount,some b.terms.id⟩

def updated : RecoveryFile K P :=
  {before b key debtor creditor price rs with
    journal := b.ledger ++ [entry b key day .principal (min principalPart p),
      entry b key day .penalty (min penalty (p-principalPart)),
      entry b key day .damages (p-principalPart-penalty)]}

theorem splitPayment (h : p ≤ gross price penalty damages) :
    min price p + min penalty (p-price) + (p-price-penalty) = p ∧
    p-price-penalty ≤ damages := by unfold gross at h; omega

local notation "F" => before b key debtor creditor price rs
local notation "U" => updated b key debtor creditor day price rs principalPart penalty p

theorem paidMore (d : Nat) :
    (U).paid d = (F).paid d + if day ≤ d then p else 0 := by
  simp [RecoveryFile.paid,updated,before,received,List.foldl_append,entry]
  split <;> omega

theorem principal (h : timely F) :
    timely U ∧ (U).unreimbursed day = (F).unreimbursed day + p := by
  constructor
  · intro d
    rw [paidMore]
    exact Nat.le_trans (h d) (Nat.le_add_right ..)
  have a : totalBy rs day ≤ (F).paid day := h day
  unfold RecoveryFile.unreimbursed
  rw [paidMore,if_pos (Nat.le_refl _)]
  change (F).paid day + p - totalBy rs day = (F).paid day - totalBy rs day + p
  omega

open Lean in
elab "recoveryCheck%" : term => do
  return mkConst (Name.num `_private.Obligations.SuretySubrogation 0 ++
    `Obligations.Surety.RecoveryFile.check)

def transfer (f : RecoveryFile K P) (d paid left : Nat) :=
  (∀ docs rights, f.handover d docs rights true =
    .ok (Money.paymentDuty f.loan.creditor f.terms.surety (EvidenceAct.provideDocuments f.loan.id) (paid-docs),
         Money.paymentDuty f.loan.creditor f.terms.surety (EvidenceAct.handOverSecurityRights f.loan.id) (paid-rights))) ∧
  f.againstDebtor d d (.originalTerms 0) = .ok (Money.paymentDuty f.loan.debtor f.terms.surety id left) ∧
  ∀ start due loss choice, f.againstDebtor d start choice loss (.special due) =
    f.againstDebtor d d (.originalTerms 0) 0 (.special due)

theorem transferExact (f : RecoveryFile K P) (d : Nat) (valid : f.terms.check = .ok ())
    (sel : f.terms.selects f.loan.id f.loan.debtor f.loan.creditor = true) :
    transfer f d (f.paid d) (f.unreimbursed d) := by
  refine ⟨?_,?_,fun start due loss choice => BookSecurityGaps.special f d start d due loss choice _⟩
  · have e : recoveryCheck% f = .ok () := by
      conv => lhs; whnf
      simp [valid,sel,Except.mapError,bind,Except.bind,pure,Except.pure]
    intro docs rights
    simp [RecoveryFile.handover,e,bind,Except.bind,pure,Except.pure]
  · simpa using f.principalAgainstDebtor d d valid sel

end Obligations.Audit.BookSubrogCuts
