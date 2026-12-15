import Audit.BookTransferLogRepeat
namespace Obligations.Audit.BookTransferLog
open BookBeneficiary
open BookExpenseLink (recourse evidence)
open BookUnified (burden contribution ledger105)
open BookBankGap (actual)
open BookAuthorArchive (Journal Queries asks)
open BookCoercion (Reading)
open IndependentGuarantee.BeneficiaryLiability (Causation)
set_option maxRecDepth 8192
set_option maxHeartbeats 3600000
open Surety (Moment)
open BookRecoup (Credit)
open IndependentGuarantee.Variation (Reimbursement)
open IndependentGuarantee.BeneficiaryLiability (Restoration)

open IndependentGuarantee.Variation hiding Moment
abbrev Back := String × Reimbursement String
abbrev Refund := String × Restoration String
def left (a : Back) : Row := (a.1,.inl a.2)
def right (a : Refund) : Row := (a.1,.inr a.2)
def merge (xs : List Back) (ys : List Refund) := xs.map left ++ ys.map right

def account (xs : List Back) := {recourse with credits := some xs}

def gather (t : Moment) (xs seen : List Back) : Except IndependentGuarantee.Variation.Error (List Back) := do
  let mut posted := seen
  for (id,row) in xs do
    if byTime row.atTime t then
      if let some prev := posted.lookup id then
        if prev != row then throw .repaymentRecord
      else posted := (id,row) :: posted
  return posted

theorem run (xs : List Back) (t : Moment) :
    (account xs).returnsThrough t =
      (gather t xs []).map (fun out => out.reverse.map Prod.snd) := by
  unfold account Recourse.returnsThrough
  simp [gather,Except.map,bind,Except.bind,pure,Except.pure,recourse,List.isEmpty]
  have bridge {u v a b : Except Error (List Back)} (p : u = a) (q : v = b)
      (same : u = v) : a = b := p.symm.trans (same.trans q)
  split <;> rename_i h <;> split <;> rename_i e <;> split at e <;> rename_i k
  all_goals
    have g := bridge h k (by
      congr 1
      funext a r
      cases r.lookup a.1 <;> rfl)
    cases g <;> cases e <;> rfl

theorem advance (t : Moment) (a : Back) (xs seen : List Back) :
    gather t (a::xs) seen =
    if through a.2.atTime t then
      match seen.lookup a.1 with
      | some prev => if prev = a.2 then gather t xs seen else .error .repaymentRecord
      | none => gather t xs (a::seen)
    else gather t xs seen := by
  obtain ⟨k,v⟩ := a
  cases ht : t.before v.atTime <;> cases hk : seen.lookup k <;>
    simp [gather,byTime,through,ht,hk] <;> first | split <;> rfl | rfl

end Obligations.Audit.BookTransferLog
