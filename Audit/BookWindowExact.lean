import Audit.BookWindowCalendar
namespace Obligations.Audit.BookWindow
open AssignedSetoff BookStrict
open Surety (Moment)
variable {P : Type} [DecidableEq P]
set_option maxHeartbeats 1500000
set_option maxRecDepth 8192

inductive Mode where | author | atReceipt | later
variable (x : Input P)

def post (m : Mode) (t : Moment) :=
  match m with
  | .author => strict x (some t)
  | .atReceipt => recorded x .inclusive322 (some t)
  | .later => recorded x .plenum54 (some t)

theorem identical (a b : Moment) (same : ∀ q ∈ events x, agrees a b q) (m : Mode) :
    post x m a = post x m b := by
  have eq (r : Reading) : recorded x r (some a) = recorded x r (some b) := by
    unfold recorded postAtBoundary
    rw [amount_eq x r a b same]
  cases m <;> simp only [post,strict,Option.any,(same x.basis (by simp [events])).2,eq]

def dates (lo hi : Moment) :=
  (lo :: marks (events x)).filter fun t => decide (le lo t ∧ le t hi)

def outcomes (m : Mode) (lo hi : Moment) :=
  (dates x lo hi).map (post x m)

theorem exact (m : Mode) (lo hi : Moment) (r : Except Issue (Setoff.Result P)) :
    r ∈ outcomes x m lo hi ↔ ∃ t, le lo t ∧ le t hi ∧ post x m t = r := by
  simp only [outcomes,dates,List.mem_map,List.mem_filter,decide_eq_true_eq]
  constructor
  · rintro ⟨t,⟨_,l,u⟩,e⟩
    exact ⟨t,l,u,e⟩
  · rintro ⟨t,l,u,rfl⟩
    obtain ⟨a,ma,low,atMost,all⟩ := stable lo t l (events x)
    exact ⟨a,⟨ma,low,trans a t hi atMost u⟩,identical x a t all m⟩

theorem same_journal (m : Mode) (lo hi : Moment) (journal : List Setoff.Match) :
    (∀ r ∈ outcomes x m lo hi, ∃ l, r = .ok l ∧ l.entries = journal) ↔
      ∀ t, le lo t → le t hi → ∃ l, post x m t = .ok l ∧ l.entries = journal := by
  constructor
  · intro h t a b
    exact h _ ((exact ..).mpr ⟨t,a,b,rfl⟩)
  · intro h r hr
    obtain ⟨t,a,b,rfl⟩ := (exact ..).mp hr
    exact h t a b
end Obligations.Audit.BookWindow
