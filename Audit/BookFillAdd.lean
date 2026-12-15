import Audit.BookFillScope
namespace Obligations.Audit.BookFill
open Consistency Composition Paragraphs ParagraphSources RegistryIdentity BookReadings BookChronology
open BookSuretyPayment
open Surety (Moment ConsecutivePayments PostedPayments)
variable {Id Party X : Type} {V : X → Type}

variable {need : Paragraph → Prop} (k : Paragraph)
def exceptFor (want : Paragraph → Prop) (n : Paragraph) (q : Paragraph) := want q ∧ q ≠ n

variable (i : Item Id Party V k) (s : Supply Id Party V (exceptFor need k))
noncomputable def add : Supply Id Party V need := by
  letI := Classical.propDecidable
  exact fun q h => if e : q = k then e.symm ▸ i else s q ⟨h,e⟩

theorem add_iff (hk : need k) (root : k ∈ roots)
    (test : (q : Paragraph) → Item Id Party V q → Prop) :
    (∀ q (h : need q), q ∈ roots → test q (add k i s q h)) ↔
      test k i ∧ ∀ q (h : exceptFor need k q), q ∈ roots → test q (s q h) := by
  constructor
  · intro pass
    constructor
    · simpa [add] using pass k hk root
    intro q h r
    simpa [add,h.2] using pass q h.1 r
  rintro ⟨one,many⟩ q h r
  by_cases e : q = k
  · subst q
    simpa [add] using one
  simpa [add,e] using many q ⟨h,e⟩ r

variable (terms : Terms) (xs : Lawsuits Id Party) (r : Profile)
theorem add_ready (hk : need k) (root : k ∈ roots) :
    allReady terms xs r (add k i s) ↔ ready i terms xs r ∧ allReady terms xs r s :=
  add_iff k i s hk root (fun _ x => ready x terms xs r)

theorem add_fits (hk : need k) (root : k ∈ roots) (o : Full V) :
    allFit terms xs r (add k i s) o ↔ fits i terms xs r o ∧ allFit terms xs r s o :=
  add_iff k i s hk root (fun _ x => fits x terms xs r o)

end Obligations.Audit.BookFill
