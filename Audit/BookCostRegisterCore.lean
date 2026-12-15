import Audit.BookTermsExpenses
namespace Obligations.Audit.BookCostRegister
open PerformanceCosts BookTerms

def sources : List Source :=
  [.statute,.otherLegalAct,.contract,.natureOfDuty,.custom,.otherUsualRequirement]

variable {I : Type} (d : Evidence I)
def has (i : I) (r : Role) := sources.any fun s => d i s == some r

theorem hasExact (i : I) (r : Role) : has d i r = true ↔ ∃ s, d i s = some r := by
  simp only [has,List.any_eq_true,beq_iff_eq]
  exact ⟨fun ⟨s,_,e⟩ => ⟨s,e⟩,fun ⟨s,e⟩ => ⟨s,by cases s <;> simp [sources],e⟩⟩

def clean (items : List I) := items.all fun i => !(has d i .debtor && has d i .creditor)
def chosen (i : I) : Role := if has d i .creditor then .creditor else .debtor

theorem canonical (o : I → Role) (h : consistent d o) : o = chosen d := by
  funext i
  unfold chosen
  split
  · next e => exact h i _ (.inl ((hasExact d i _).mp e))
  next e =>
    obtain ⟨r,u⟩ := always_assigned d i
    rw [h i r u]
    cases r with
    | debtor => rfl
    | creditor =>
      rcases u with a|⟨_,b⟩
      · exact False.elim (e ((hasExact d i _).mpr a))
      exact b

theorem cleanExact (items : List I) (cover : ∀ i, i ∈ items) :
    clean d items = true ↔ ¬ collision d := by
  rw [clean,List.all_eq_true]
  constructor
  · rintro h ⟨i,s,t,a,b⟩
    have u := h i (cover i)
    simp [(hasExact d i _).mpr ⟨s,a⟩,(hasExact d i _).mpr ⟨t,b⟩] at u
  intro h i _
  cases a : has d i .debtor <;> cases b : has d i .creditor <;> try rfl
  obtain ⟨s,u⟩ := (hasExact d i _).mp a
  obtain ⟨t,v⟩ := (hasExact d i _).mp b
  exact False.elim (h ⟨i,s,t,u,v⟩)

theorem resolution (items : List I) (cover : ∀ i, i ∈ items) (o : I → Role) :
    consistent d o ↔ clean d items = true ∧ o = chosen d := by
  rw [cleanExact d items cover,← assignment_exact]
  constructor
  · exact fun h => ⟨⟨o,h⟩,canonical d o h⟩
  rintro ⟨⟨y,h⟩,rfl⟩
  rwa [← canonical d y h]

end Obligations.Audit.BookCostRegister
