import Audit.BookFillTitleFit
namespace Obligations.Audit.BookFill
open Consistency Composition Paragraphs ParagraphSources RegistryIdentity BookReadings BookChronology
open BookSuretyPayment
open Surety (Moment ConsecutivePayments PostedPayments)
variable {Id Party X : Type} {V : X → Type}
variable [DecidableEq Id] [DecidableEq Party]
  (p : ConsecutivePayments Id Party) (q : BookSanctions.Case Id Party)
  (terms : Terms) (xs : Lawsuits Id Party)

variable {K : Type} {need : Paragraph → Prop} (root : K → Paragraph)

def outside (need : Paragraph → Prop) (root : K → Paragraph) (n : Paragraph) :=
  need n ∧ ¬ ∃ k, root k = n

variable (items : ∀ k, Item Id Party V (root k))
  (s : Supply Id Party V (outside need root))

noncomputable def insertGroup : Supply Id Party V need := by
  letI := Classical.propDecidable
  exact fun n h => if mem : ∃ k, root k = n then
    (Classical.choose_spec mem : root (Classical.choose mem) = n) ▸ items (Classical.choose mem)
    else s n ⟨h,mem⟩

theorem inserted (inj : ∀ i j, root i = root j → i = j) (k : K) (h : need (root k)) :
    insertGroup root items s (root k) h = items k := by
  have mem : ∃ i, root i = root k := ⟨k,rfl⟩
  unfold insertGroup
  rw [dif_pos mem]
  have e := inj _ k (Classical.choose_spec mem)
  have castItem (j : K) (eq : root j = root k) (same : j = k) :
      (eq ▸ items j : Item Id Party V (root k)) = items k := by
    subst j
    rfl
  exact castItem _ _ e

theorem group_iff (inj : ∀ i j, root i = root j → i = j)
    (eligible : ∀ k, need (root k)) (primary : ∀ k, root k ∈ roots)
    (test : (n : Paragraph) → Item Id Party V n → Prop) :
    (∀ n h, n ∈ roots → test n (insertGroup root items s n h)) ↔
      (∀ k, test (root k) (items k)) ∧ ∀ n h, n ∈ roots → test n (s n h) := by
  constructor
  · intro all
    constructor
    · intro k
      rw [← inserted root items s inj k (eligible k)]
      exact all _ _ (primary k)
    rintro n ⟨h,absent⟩ valid
    simpa [insertGroup,absent] using all n h valid
  rintro ⟨group,other⟩ n h valid
  by_cases mem : ∃ k, root k = n
  · obtain ⟨k,rfl⟩ := mem
    rw [inserted root items s inj]
    exact group k
  simpa [insertGroup,mem] using other n ⟨h,mem⟩ valid

end Obligations.Audit.BookFill
