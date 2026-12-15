import Audit.BookTransferLogUnique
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

def paid : List (Reimbursement String) → Nat
  | [] => 0
  | a::xs => a.amount + paid xs

theorem add (rs ss : List (Reimbursement String)) : paid (rs ++ ss) = paid rs + paid ss := by
  induction rs with
  | nil => simp [paid]
  | cons a rs ih => simp [paid,ih,Nat.add_assoc]

theorem fromAccount (xs : List Back) (ys : List Refund) (t : Moment)
    (le : through t actual.cut) (ok : admitted (merge xs ys)) :
    ∃ rs, (account xs).returnsThrough t = .ok rs ∧
      paid rs = (state (merge xs ys) t).reimbursed := by
  obtain ⟨out,h,unique,m⟩ := gathered xs ys t le ok
  rw [run,h]
  refine ⟨out.reverse.map Prod.snd,rfl,?_⟩
  let f := weight t Credit.reimbursed
  have equiv : total f (merge xs ys) = total f (out.map left) := by
    apply invariant
    rintro ⟨k,r|r⟩ hn
    · have vis : through r.atTime t := by
        by_cases seen : through r.atTime t
        · exact seen
        exact False.elim (hn (if_neg (fun h => seen h.2)))
      simp [merge,ChoiceLossBook.mem_append,List.mem_map,left,right,m]
      constructor
      · rintro ⟨a,mem,key,e⟩
        exact ⟨a,⟨mem,by rw [e]; exact vis⟩,key,e⟩
      rintro ⟨a,⟨mem,_⟩,key,e⟩
      exact ⟨a,mem,key,e⟩
    apply False.elim
    apply hn
    obtain ⟨v,z,u,n⟩ := r
    cases v <;> cases z <;> simp [f,weight,credit,BookRecoup.start]
  change _ = total f (merge xs ys)
  rw [equiv]
  have sub : ∀ a ∈ out, through a.2.atTime t := fun a mem => ((m a).mp mem).2
  clear m h equiv
  induction out with
  | nil => rfl
  | cons a out ih =>
    have ne : left a ∉ out.map left := by
      intro mem
      obtain ⟨b,inList,eq⟩ := List.mem_map.mp mem
      have same : b = a := Prod.ext (congrArg (fun r : Row => r.1) eq) (Sum.inl.inj (congrArg Prod.snd eq))
      exact unique.1 (same ▸ inList)
    have good := sub a (.head _)
    have vis : visible (left a) = true := decide_eq_true ⟨trans good le,.inl rfl⟩
    have amountAt : f (left a) = a.2.amount := if_pos (And.intro vis good)
    rw [List.reverse_cons,List.map_append,add]
    simp only [List.map_cons]
    rw [total,if_neg ne,amountAt,
      ih unique.2 (fun b mb => sub b (.tail _ mb))]
    simp [paid,Nat.add_comm]

end Obligations.Audit.BookTransferLog
