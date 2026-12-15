import Audit.BookReconcileLogShared
namespace Obligations.Audit.BookReconcileLog
open BookTransferLog
open BookBankGap (actual)
open BookRecoup (Credit)
open Surety (Moment)
open IndependentGuarantee.Variation (byTime)
open IndependentGuarantee.BeneficiaryLiability
set_option maxRecDepth 8192
set_option maxHeartbeats 2400000

def charge (a : Refund) (v : Victim) (h : Head String) (t : Moment) :=
  if a.2.victim = v ∧ a.2.head = h ∧ through a.2.atTime t then a.2.amount else 0

theorem appendOne (ys : List Refund) (a : Refund) (v : Victim) (h : Head String) (t : Moment) :
    restoredBy (ys ++ [a]) v h t = restoredBy ys v h t + charge a v h t := by
  simp [restoredBy,List.foldl_append,charge,through,byTime,and_assoc]
  split <;> rfl

theorem fold (out : List Refund) (v : Victim) (h : Head String) (t : Moment)
    (k : Credit → Nat) (u : once out)
    (link : ∀ a ∈ out, weight t k (right a) = charge a v h t) :
    restoredBy out.reverse v h t = total (weight t k) (out.map right) := by
  induction out with
  | nil => rfl
  | cons a out ih =>
    have fresh : right a ∉ out.map right := by
      intro m
      obtain ⟨b,mb,e⟩ := List.mem_map.mp m
      have eq : b = a := Prod.ext (congrArg (fun r : Row => r.1) e)
        (Sum.inr.inj (congrArg Prod.snd e))
      exact u.1 (eq ▸ mb)
    rw [List.reverse_cons,appendOne,List.map_cons,total,if_neg fresh,link a (.head _),
      ih u.2 (fun b m => link _ (.tail _ m)),Nat.add_comm]

theorem sameTotal (xs : List Back) (ys out : List Refund) (t : Moment) (k : Credit → Nat)
    (empty : ∀ a : Back, k (credit (left a)) = 0)
    (mem : ∀ a, a ∈ out ↔ a ∈ filtered ys actual.cut) :
    total (weight t k) (merge xs ys) = total (weight t k) (out.map right) := by
  apply invariant
  rintro ⟨id,r|r⟩ hn
  · have e := empty (id,r)
    exact False.elim (hn (by unfold weight; split; exact e; rfl))
  have vis : visible (right (id,r)) = true := by
    apply Classical.byContradiction
    intro bad
    exact hn (if_neg (fun z => bad z.1))
  simp [merge,ChoiceLossBook.mem_append,List.mem_map,right,left,mem,chosen] at vis ⊢

  constructor
  · rintro ⟨a,m,e,f⟩
    exact ⟨a,⟨m,by rw [e,f]; exact vis⟩,e,f⟩
  rintro ⟨a,⟨m,_⟩,e,f⟩
  exact ⟨a,m,e,f⟩

end Obligations.Audit.BookReconcileLog
