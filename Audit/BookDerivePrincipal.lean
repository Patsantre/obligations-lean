import Audit.BookDeriveCollateral
namespace Obligations.Audit.BookDerive
open Consistency Composition Paragraphs ParagraphFields RegistryIdentity BookReadings
open IndependentGuarantee.BeneficiaryLiability
set_option maxRecDepth 8192
set_option maxHeartbeats 1500000
open BookEnumerate

open Security
theorem position_eq {K P : Type} (x y : Position K P) (a : x.id = y.id)
    (b : x.debtor = y.debtor) (c : x.creditor = y.creditor) (d : x.balance = y.balance)
    (e : x.basis = y.basis) (f : x.due = y.due) : x = y := by
  cases x
  cases y
  cases a
  cases b
  cases c
  cases d
  cases e
  cases f
  rfl

def principal : Method ⟨.security,0⟩ := by
  rintro ⟨K,eq,P,J,_⟩ a
  let h := a.history
  let p := loanPosition h.loan h.status h.calendar a.cut.day
  refine ⟨some (⟨p,fun j => (h.instrument j).backing p⟩,h.instrument),?_⟩
  rintro ⟨⟨v,b⟩,f⟩ w
  have backing : b = fun j => (h.instrument j).backing p :=
    funext fun j => (w.2 () j (.backing _) rfl).symm
  obtain ⟨hf,hi,hd,hc,hb,ht,_⟩ := w.1
  have same : v = p := by
    apply position_eq
    all_goals cases st : a.history.status <;>
      simp [p,h,loanPosition,Installments.position,Installments.positionAfterReturns,st] at *
    all_goals first | assumption | exact ht.1 | rw [ht.2,hb]
    all_goals rename_i term; cases term.schedule a.history.calendar a.cut.day <;> simp
  change f = h.instrument at hf
  rw [same,backing,hf]

end Obligations.Audit.BookDerive
