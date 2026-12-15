import Audit.BookFillBlock
namespace Obligations.Audit.BookFill
open Consistency Composition Paragraphs ParagraphSources RegistryIdentity BookReadings
open BookChronology hiding Field
open BookSuretyPayment
open BookBankGap (Field)
variable {Id Party X : Type} {V : X → Type}
variable (terms : Terms) (xs : Lawsuits Id Party) (r : Profile)
open Surety (Moment)
variable {K : Type} [DecidableEq K]
variable (b : Block K) (d : b.Source)
variable (o : Full (b.fields Id Party V)) (s : Supply Id Party (b.fields Id Party V) b.remaining)
local notation "I" => b.item (Id := Id) (Party := Party) d V

theorem Block.unique (ok : b.valid terms r d) (y z : b.values)
    (hy : b.solved terms r d y) (hz : b.solved terms r d z) : y = z := by
  funext i
  have eq := LocalVariants.fixed_same _ (afterBank_fixed _ (b.need i)) (b.args i) _ _ _ (ok i) (hy i) (hz i)
  simpa [LocalVariants.same,b.unrestricted] using eq

theorem Block.ready (ok : b.valid terms r d) (i : K) :
    BookFill.ready (I i) terms xs r := by
  refine ⟨ok i,?_⟩
  intro x y _ _ eq
  have h : x = y := by simpa [LocalVariants.same,b.unrestricted] using eq
  rw [h]

theorem Block.fit :
    (∀ i, fits (I i) terms xs r o) ↔ b.solved terms r d (b.read o) := by
  constructor
  · intro test i
    obtain ⟨v,w,h⟩ := test i
    rw [(b.line_iff o i v).mp h]
    exact w
  exact fun test i => ⟨_,test i,(b.line_iff o i _).mpr rfl⟩

noncomputable def Block.add : Supply Id Party (b.fields Id Party V) afterBank :=
  insertGroup b.root I s

theorem Block.ready_all (ok : b.valid terms r d) :
    allReady terms xs r (b.add d s) ↔ allReady terms xs r s :=
  (group_iff b.root I s b.distinct b.need b.primary (fun _ i => BookFill.ready i terms xs r)).trans
    (and_iff_right (b.ready terms xs r d ok))

theorem Block.fit_all :
    allFit terms xs r (b.add d s) o ↔ b.solved terms r d (b.read o) ∧ allFit terms xs r s o :=
  (group_iff b.root I s b.distinct b.need b.primary (fun _ i => fits i terms xs r o)).trans
    (and_congr (b.fit terms xs r d o) Iff.rfl)

def Block.append (y : b.values) (tail : (i : X) → V i) : (j : K ⊕ X) → b.extend V j
  | .inl k => y k
  | .inr i => tail i

end Obligations.Audit.BookFill
