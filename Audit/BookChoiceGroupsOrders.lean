import Audit.BookChoiceGroupsPower
import Audit.BookSourceOrdersTerms
namespace Obligations.Audit.BookChoiceGroups
open BookRemedies ChoiceOfPerformance
variable (m : Menu) (p : Holder) (ns : Mail)

def picks : List (Option Pick) :=
  match result m p ns with
  | none => [none]
  | some _ => (ns.filter fun n => decide (eligible (choices m p) (encode m n))).map
      fun n => some (codes m.count n.item)

theorem silent : result m p ns = none ↔ ∀ n ∈ ns, ¬ effective m p n := by
  rw [result,absent]
  constructor
  · exact fun f n a b => f _ (List.mem_map.mpr ⟨n,a,rfl⟩) ((admitted ..).mpr b)
  intro f z a
  obtain ⟨n,b,rfl⟩ := List.mem_map.mp a
  exact fun h => f n b ((admitted ..).mp h)

theorem pickExact (g : Option Pick) :
    g ∈ picks m p ns ↔ ∃ ys, Reorder ns ys ∧ g = result m p ys := by
  unfold picks
  cases z : result m p ns with
  | none =>
    simp only [List.mem_cons,List.not_mem_nil,or_false]
    constructor
    · exact fun h => ⟨ns,.keep _,h.trans z.symm⟩
    rintro ⟨ys,r,rfl⟩
    exact (silent ..).mpr fun n a => (silent ..).mp z n ((same_items r n).mpr a)
  | some item =>
    simp only [List.mem_map,List.mem_filter,decide_eq_true_eq]
    constructor
    · rintro ⟨n,⟨a,b⟩,rfl⟩
      obtain ⟨ys,r⟩ := promote ns n a
      exact ⟨_,r,by rw [head,if_pos b]⟩
    rintro ⟨ys,r,rfl⟩
    cases k : result m p ys with
    | none =>
      have bad := (silent m p ns).mpr fun n a => (silent ..).mp k n ((same_items r n).mp a)
      rw [z] at bad
      contradiction
    | some x =>
      obtain ⟨v,a,b,c⟩ := origin (choices m p) (ys.map (encode m)) x k
      obtain ⟨n,t,rfl⟩ := List.mem_map.mp a
      exact ⟨n,⟨(same_items r n).mpr t,b⟩,congrArg some c⟩

variable (gs : Grants)
def outcomes := (persons gs).bind fun h => picks m h ns

theorem outcomeExact (g : Option Pick) : g ∈ outcomes m ns gs ↔
    ∃ h ∈ persons gs, ∃ ys, Reorder ns ys ∧ g = result m h ys := by
  simp only [outcomes,BookSourceOrders.bindMem,pickExact]

end Obligations.Audit.BookChoiceGroups
