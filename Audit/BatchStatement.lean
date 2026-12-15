import Audit.BatchWireRegistry

namespace Obligations.Audit.BatchStatement
open Consistency Composition BatchWires BatchPayments BatchWireRegistry WireConsistency
open Surety (Moment)

theorem filtered_repeat (xs ys : List String) (k : String) (f : String → Bool) (drop : f k = false) :
    (unique (xs ++ k :: ys)).filter f = (unique (xs ++ ys)).filter f := by
  induction xs generalizing f with
  | nil =>
    simp only [List.nil_append,unique,List.filter,drop,filters]
    have same : (fun i => (i != k) && f i) = f := by
      funext i
      by_cases h : i = k <;> simp [h,drop]
    rw [same]
  | cons h t ih =>
    simp only [List.cons_append,unique,List.filter,filters]
    have e := ih (fun i => (i != h) && f i) (by simp [drop])
    cases f h <;> first | exact e | exact congrArg (h :: ·) e

theorem repeat_id (xs ys : List String) (k : String) (mem : k ∈ xs) :
    unique (xs ++ k :: ys) = unique (xs ++ ys) := by
  induction xs with
  | nil => contradiction
  | cons h t ih =>
    rw [List.cons_append,List.cons_append,unique,unique]
    rcases List.mem_cons.mp mem with eq | m
    · subst h
      rw [filtered_repeat t ys k (· != k) (by simp)]
    · rw [ih m]

variable {I P : Type} [DecidableEq P]
variable (s : BatchIdentityFields.Archive P) (req : I → BatchIdentityFields.Request P) (cut : Moment)
  (reading : Reading) (reg : Register P) (docs : List String)

theorem duplicate (xs ys : List String) (doc : String) (mem : reg.operation doc ∈ xs.map reg.operation) :
    model s req cut reading reg (xs ++ doc :: ys) = model s req cut reading reg (xs ++ ys) := by
  have eq : ids reg (xs ++ doc :: ys) = ids reg (xs ++ ys) := by
    simp only [ids,List.map_append,List.map,repeat_id _ _ _ mem]
  simp only [BatchWireRegistry.model,base,aligned,reports,prior,complete,events,rows,eq]

def debit (z : String × Nat) :=
  (BatchWireAgreement.statement (reg.lookup z.1) reading cut.day z.2).transfer.debit

def fee (z : String × Nat) := (reg.lookup z.1).fee

theorem charges (xs : List (String × Nat)) :
    sum (debit cut reading reg) xs =
      sum (fun e : BatchTimeline.Event P => e.payment.cash) (xs.map (fun z => event (reg.lookup z.1) z.2)) +
      sum (fee reg) xs := by
  induction xs with
  | nil => rfl
  | cons h t ih =>
    rw [sum,ih,List.map,sum,sum]
    change (reg.lookup h.1).amount + (reg.lookup h.1).fee + _ =
      ((reg.lookup h.1).amount + _) + ((reg.lookup h.1).fee + _)
    omega

theorem conservation (a : Assessment (BatchParagraphs.Input P) Unit) (rs : List Answer)
    (x : BatchSettlement.Base I P) (ok : Witness (model s req cut reading reg docs) a (rs,x)) :
    let lines := rows reading cut.day reg docs
    BatchCash.total x.1.ledger.book + sum (fun z => z.2 .unapplied) rs + sum (fee reg) lines =
      BatchCash.total a.history.1 + sum (debit cut reading reg) lines := by
  have paid := BatchCash.final_balance s req cut (events reading cut.day reg docs) a rs x ⟨ok.1.1,ok.2⟩
  dsimp only
  rw [paid,charges,Nat.add_assoc]
  rfl

end Obligations.Audit.BatchStatement
