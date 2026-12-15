import Audit.BookForfeitReach
import Audit.PortionPartitionConsistency
namespace Obligations.Audit.BookForfeit
open Penalty CurrencyClause
variable {K P : Type}

structure Record where
  period : Period
  day : Nat
  expected : Nat

def agrees (i : Incident K P) (t : Tariff) (rs : List Record) (m : Mask) :=
  ∀ r ∈ rs, charge i t r.period r.day m = r.expected

def dates : List Record → List Nat
  | [] => []
  | r :: rs => (offsets r.period r.day).map (r.period.firstDay + ·) ++ dates rs

theorem included (rs : List Record) (r : Record) (h : r ∈ rs) (j : Nat)
    (hj : j ∈ offsets r.period r.day) : r.period.firstDay + j ∈ dates rs := by
  induction rs with
  | nil => contradiction
  | cons a xs ih =>
    rcases List.mem_cons.mp h with e|e
    · subst a
      exact List.mem_append_of_mem_left _ (List.mem_map.mpr ⟨j,hj,rfl⟩)
    exact List.mem_append_of_mem_right _ (ih e)

def candidates (i : Incident K P) (rs : List Record) :=
  subsets ((dates rs).eraseDups.filter fun d => i.responsibleOn d == .unknown)

theorem sufficient (i : Incident K P) (t : Tariff) (rs : List Record) :
    (∃ m, agrees i t rs m) ↔
    ∃ ds ∈ candidates i rs, agrees i t rs (fun d => decide (d ∈ ds)) := by
  constructor
  · rintro ⟨m,h⟩
    let l := (dates rs).eraseDups.filter fun d => i.responsibleOn d == .unknown
    refine ⟨l.filter m, filtered l m, ?_⟩
    intro r hr
    rw [← h r hr]
    let n : Mask := fun d => decide (d ∈ l.filter m)
    let k : Mask := fun d => if i.responsibleOn d = .unknown then n d else m d
    have e : resolve i n = resolve i k := by
      unfold resolve
      congr 1
      funext d
      dsimp only [k]
      cases i.responsibleOn d <;> rfl
    change scaled t ((resolve i n).bases r.period r.day false) = _
    rw [e,onDays i r.period r.day k m false]
    · rfl
    intro j hj
    have he := included rs r hr j hj
    dsimp only [k]
    split
    next hx => simp [n,l,List.mem_filter,PortionPartitionConsistency.mem_eraseDups_iff,he,hx]
    next => rfl
  · rintro ⟨ds,_,a⟩
    exact ⟨_,a⟩

end Obligations.Audit.BookForfeit
