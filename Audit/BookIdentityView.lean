import Audit.BookIdentityNormalize
namespace Obligations.Audit.BookFill.Identity
open Consistency Composition Paragraphs ParagraphSources RegistryIdentity BookReadings BookChronology
open BookSuretyPayment
variable {Id Party I : Type} [DecidableEq Id] [DecidableEq Party] {r : Profile}
variable (d : Case Id Party r)
local notation "D" => rest d.terms d.rows
local notation "R" => refsAt (location d.p d.cut d.day D)
local notation "W" => whole d.p d.out d.a d.b d.other d.cut d.day d.amount D
local notation "F" => BookColumns.book R W
local notation "A" => fun xs => assess (stamp d.cut d.day xs) r
set_option maxHeartbeats 1500000

structure Question where
  q : Paragraph
  args : (entry q).schema.Parameters
  facts : Assessment (instanceAt q args).History (instanceAt q args).Reading

abbrev Reply := (q : Paragraph) × (args : (entry q).schema.Parameters) × Option (instanceAt q args).Outcome

noncomputable def answer (b : Question) : Reply :=
  ⟨b.q,b.args,standard b.q b.args b.facts⟩

def query (xs : Lawsuits Id Party) (q : Paragraph) : Question :=
  let slot := index R (q,())
  ⟨number R slot,(F).args slot,inputs R F ((A) xs) slot⟩

def reply (y : (planOf d).Result) (q : Paragraph) : Reply :=
  let slot := index R (q,())
  ⟨number R slot,(F).args slot,y.2 (q,())⟩

def regular (xs : Lawsuits Id Party) (y : (planOf d).Result) :=
  ∀ q, LocalVariants.fixed (leader q) = true → reply d y q = answer (query d xs q)

theorem regularize (xs : Lawsuits Id Party) (y : (planOf d).Result)
    (w : Witness (planOf d).model ((planOf d).view xs) y) :
    ∃ z, Witness (planOf d).model ((planOf d).view xs) z ∧ z.1 = y.1 ∧ regular d xs z := by
  obtain ⟨z,wz,eq,ok⟩ := normalize R F (domain (histories d.cut d.day) r) ((A) xs)
    (d.good.1 (stamp d.cut d.day xs) rfl) y w
  refine ⟨z,wz,eq,?_⟩
  intro q fix
  have on := active d.p d.out d.a d.b d.other d.cut d.day d.amount d.terms d.rows q (stamp d.cut d.day xs)
  have e := ok (q,()) on fix
  exact congrArg (fun x => (⟨_,(F).args (index R (q,())),x⟩ : Reply)) e

end Obligations.Audit.BookFill.Identity
