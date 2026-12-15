import Audit.BookCellTests
namespace Obligations.Audit.BookCitation
open EvidenceCopies
set_option maxRecDepth 8192
set_option maxHeartbeats 2000000
set_option synthInstance.maxSize 512
open BookIndemnity BookApportion BookCell

inductive Term where
  | minimum (n : Nat)
  | maximum (n : Nat)
  | exactly (n : Nat)
  | exceptAmount (n : Nat)
  deriving Repr, DecidableEq

def accepts (t : Term) (n : Nat) : Bool :=
  match t with
  | .minimum x => decide (x ≤ n)
  | .maximum x => decide (n ≤ x)
  | .exactly x => decide (n = x)
  | .exceptAmount x => decide (n ≠ x)

structure Direction where
  source : String
  pool : String
  receipt : String
  loss : String
  term : Term
  deriving Repr, DecidableEq

inductive Problem where
  | missingReceipt | otherPeriod | otherPool | missingLoss
  deriving Repr, DecidableEq

def refers (d : Direction) (r : Line) :=
  r.key = d.receipt ∧ r.body.pool = d.pool

def located (ls : Schedule) (xs : Book) (d : Direction) :=
  (∃ r ∈ xs, refers d r) ∧ d.loss ∈ (ls d.pool).keys

def issue (ls : Schedule) (xs other : Book) (d : Direction) : Option Problem :=
  if xs.any (fun r => decide (r.key = d.receipt ∧ r.body.pool = d.pool)) then
    if d.loss ∈ (ls d.pool).keys then none else some .missingLoss
  else if xs.any (fun r => decide (r.key = d.receipt)) then some .otherPool
  else if other.any (fun r => decide (r.key = d.receipt)) then some .otherPeriod
  else some .missingReceipt

def unresolved (ls : Schedule) (xs other : Book) (ds : List Direction) :=
  ds.filter fun d => (issue ls xs other d).isSome

theorem link_exact (ls : Schedule) (xs other : Book) (d : Direction) :
    issue ls xs other d = none ↔ located ls xs d := by
  simp only [issue,located,refers,List.any_eq_true,decide_eq_true_eq]
  by_cases hit : ∃ r ∈ xs, r.key = d.receipt ∧ r.body.pool = d.pool
  · simp [hit]
  rw [if_neg hit]
  split
  · simp [hit]
  split <;> simp [hit]

theorem missing_exact (ls : Schedule) (xs other : Book) (ds : List Direction) (d : Direction) :
    d ∈ unresolved ls xs other ds ↔ d ∈ ds ∧ ¬ located ls xs d := by
  rw [unresolved,List.mem_filter,← link_exact ls xs other d]
  cases issue ls xs other d <;> simp

def linked (ls : Schedule) (xs other : Book) (ds : List Direction) :=
  ds.all fun d => (issue ls xs other d).isNone

theorem linked_exact (ls : Schedule) (xs other : Book) (ds : List Direction) :
    linked ls xs other ds = true ↔ ∀ d ∈ ds, located ls xs d := by
  rw [linked,List.all_eq_true]
  apply forall_congr'
  intro d
  rw [← link_exact ls xs other d]
  cases issue ls xs other d <;> simp

theorem compact_link (ls : Schedule) (xs : Book) (ok : Coherent xs) (d : Direction) :
    located ls xs d ↔ located ls (compact xs) d := by
  apply and_congr_left
  intro _
  constructor
  · rintro ⟨r,m,k,p⟩
    obtain ⟨y,h,e,b,_⟩ := covers _ ok _ m
    exact ⟨y,h,e.trans k,by rw [b,p]⟩
  exact fun ⟨r,m,w⟩ => ⟨r,EvidenceCopies.source _ _ m,w⟩

end Obligations.Audit.BookCitation
