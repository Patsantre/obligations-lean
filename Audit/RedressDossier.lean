import Audit.RedressRoster

namespace Obligations.Audit.RedressDossier
open IndependentGuarantee Variation GuarantorLiability GuaranteeResponse
variable {K P I : Type} [DecidableEq K] [DecidableEq P]
variable (t : Moment) (ids : List I) (proc : I → Proceedings K P) (facts : I → Evidence K P)

/-- Реконструкция для дела, где номер убытка един для всех требований.
Убыток, требующий разделения между несколькими требованиями, оставляем открытым. -/
def losses (i : I) := (facts i).losses.filter fun x => byTime x.2.incurred t

def separate := ids.all fun i => ids.all fun j =>
  (losses t facts i).all fun x => (losses t facts j).all fun y =>
    x.1 != y.1 || decide ((proc i).demand = (proc j).demand ∧ x.2 = y.2)

def Separate := ∀ i ∈ ids, ∀ j ∈ ids,
  ∀ x ∈ losses t facts i, ∀ y ∈ losses t facts j,
    x.1 = y.1 → (proc i).demand = (proc j).demand ∧ x.2 = y.2

theorem separate_ok : separate t ids proc facts = true ↔ Separate t ids proc facts := by
  simp only [separate,Separate,List.all_eq_true,Bool.or_eq_true,bne_iff_ne,decide_eq_true_eq]
  constructor
  · intro h i m j n x a y b eq
    exact (h i m j n x a y b).resolve_left (fun ne => ne eq)
  · intro h i m j n x a y b
    by_cases eq : x.1 = y.1
    · exact .inr (h i m j n x a y b eq)
    · exact .inl eq

variable (f : File K P)

def check := RedressRoster.check f.caseData f.original.id t ids proc &&
  (ids.all fun i => decide ((facts i).guarantee = f.original.id ∧
    (facts i).demand = (proc i).demand)) && separate t ids proc facts

structure Reviewed : Prop where
  roster : RedressRoster.Complete f.caseData f.original.id t ids proc
  matching : ∀ i ∈ ids, (facts i).guarantee = f.original.id ∧ (facts i).demand = (proc i).demand
  losses : Separate t ids proc facts

theorem check_ok : check t ids proc facts f = true ↔ Reviewed t ids proc facts f := by
  simp only [check,Bool.and_eq_true,RedressRoster.check_ok,List.all_eq_true,decide_eq_true_eq,separate_ok]
  exact ⟨fun h => ⟨h.1.1,h.1.2,h.2⟩,fun h => ⟨⟨h.roster,h.matching⟩,h.losses⟩⟩

theorem unique_index (d : ReturnCapacity.distinct (ids.map fun i => (proc i).demand))
    {i j : I} (m : i ∈ ids) (n : j ∈ ids) (same : (proc i).demand = (proc j).demand) : i = j := by
  induction ids with
  | nil => cases m
  | cons k ks ih =>
    rcases List.mem_cons.mp m with rfl | mi <;> rcases List.mem_cons.mp n with rfl | nj
    · rfl
    · exact False.elim (d.1 (List.mem_map.mpr ⟨j,nj,same.symm⟩))
    · exact False.elim (d.1 (List.mem_map.mpr ⟨i,mi,same⟩))
    · exact ih d.2 mi nj

theorem indexed (h : Reviewed t ids proc facts f) (k : K) :
    RedressRoster.Sent f.caseData f.original.id t k ↔
      ∃ i ∈ ids, (proc i).demand = k ∧ (facts i).demand = k ∧
        ∀ j ∈ ids, (proc j).demand = k → j = i := by
  rw [← h.roster.coverage,List.mem_map]
  constructor
  · rintro ⟨i,m,eq⟩
    exact ⟨i,m,eq,(h.matching i m).2.trans eq,fun j n e =>
      unique_index ids proc h.roster.unique n m (e.trans eq.symm)⟩
  · rintro ⟨i,m,eq,_⟩
    exact ⟨i,m,eq⟩

theorem unique_loss (h : Reviewed t ids proc facts f) {i j : I} (m : i ∈ ids) (n : j ∈ ids)
    {x y : K × GuarantorLiability.Loss P} (a : x ∈ losses t facts i) (b : y ∈ losses t facts j)
    (same : x.1 = y.1) : i = j ∧ x = y := by
  obtain ⟨key,val⟩ := h.losses i m j n x a y b same
  exact ⟨unique_index ids proc h.roster.unique m n key,Prod.ext same val⟩

end Obligations.Audit.RedressDossier
