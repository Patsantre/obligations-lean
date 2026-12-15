import Audit.BookOrderFormCommonCache
namespace Obligations.Audit.BookFill.Sales.Timed.OrderAudit
open Consistency Composition BookReadings BookChronology Identity Events Surety Origin
variable {P I K : Type} [DecidableEq P]
namespace FromForm
variable {B : Type} [DecidableEq B] (z : Intake.Packet P B)
  (rows : List (Notice String)) (o : Order) (s : Summary String P)
open BookSuretyPayment
set_option maxHeartbeats 2600000
set_option maxRecDepth 8192
namespace Common
open Timeline Timeline.Slices Timeline.Slices.Vouchers
local instance bankDecidable : DecidableEq (BankId P) := fun _ _ => inferInstance
local instance rowDecidable : DecidableEq (BankId P × Int) := fun _ _ => inferInstance

abbrev Sheet (P : Type) := List (BankId P × Int)
variable (ar : Archive P) (req : I → Request P B) (early : Early) (ids : List I)

def values (k : BankId P) (ts : Sheet P) :=
  ts.filterMap fun row => if row.1 = k then some row.2 else none

theorem none_at (k : BankId P) (ts : Sheet P) (no : ∀ n, (k,n) ∉ ts) :
    values k (OrderAudit.distinct ts) = [] := by
  induction ts with
  | nil => rfl
  | cons x xs ih =>
    specialize ih (fun n m => no n (.tail _ m))
    have ne : x.1 ≠ k := by
      intro e
      exact no x.2 (List.mem_cons.mpr (.inl (by rw [← e])))
    rw [OrderAudit.distinct]
    split
    · exact ih
    simp [values,List.filterMap,ne] at ih ⊢
    exact ih

theorem one_at (k : BankId P) (n : Int) (ts : Sheet P)
    (has : (k,n) ∈ ts) (agree : ∀ m, (k,m) ∈ ts → m = n) :
    values k (OrderAudit.distinct ts) = [n] := by
  induction ts with
  | nil => contradiction
  | cons x xs ih =>
    have only := fun m (h : (k,m) ∈ xs) => agree m (.tail _ h)
    rw [OrderAudit.distinct]
    split
    · rename_i h
      exact ih ((List.mem_cons.mp has).elim (fun e => e.symm ▸ h) id) only
    rename_i no
    by_cases key : x.1 = k
    · have eq : x = (k,n) := Prod.ext key (agree x.2 (List.mem_cons.mpr (.inl (by rw [← key]))))
      subst x
      have empty := none_at k xs (fun m h => no (by rw [← only m h]; exact h))
      simp [values,List.filterMap] at empty ⊢
      exact empty
    have hit := ih ((List.mem_cons.mp has).resolve_left (fun e => key (congrArg Prod.fst e.symm))) only
    simp [values,List.filterMap,key] at hit ⊢
    exact hit


def entries : Sheet P := ids.bind fun i =>
  match (req i).difference with
  | none => []
  | some n => [((req i).bank,n)]

def merge := {ar with amounts := OrderAudit.distinct (entries req ids)}

def compatible := ∀ i j a b, (req i).bank = (req j).bank →
  (req i).difference = some a → (req j).difference = some b → a = b

theorem entry_iff (k : BankId P) (n : Int) :
    (k,n) ∈ entries req ids ↔
      ∃ i ∈ ids, (req i).bank = k ∧ (req i).difference = some n := by
  rw [entries,Composition.member_bind]
  apply exists_congr
  intro i
  cases (req i).difference <;> simp [eq_comm]

theorem merged (cover : ∀ i, i ∈ ids) (ok : compatible req) (i : I) (n : Int)
    (h : (req i).difference = some n) : Events.amountAt (merge ar req ids) (req i).bank = some n := by
  change Events.unique (values (req i).bank (OrderAudit.distinct (entries req ids))) = _
  have mem := (entry_iff req ids (req i).bank n).mpr ⟨i,cover i,rfl,h⟩
  have eq (m : Int) (a : ((req i).bank,m) ∈ entries req ids) : m = n := by
    obtain ⟨j,_,e,b⟩ := (entry_iff ..).mp a
    exact ok j i m n e b h
  rw [one_at _ _ _ mem eq]
  rfl

end Common
end FromForm
end Obligations.Audit.BookFill.Sales.Timed.OrderAudit
