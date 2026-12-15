import Audit.BookOverlapExact
namespace Obligations.Audit.BookFill.Identity
open Consistency Composition Paragraphs ParagraphSources RegistryIdentity BookReadings BookChronology
open BookSuretyPayment
variable {Id Party I : Type} [DecidableEq Id] [DecidableEq Party] {r : Profile}
variable (cases : I → Case Id Party r)
local notation "P" => fun i => planOf (cases i)
variable (edge : Portfolio.Links I) (scope : (I → Lawsuits Id Party) → Prop)
local notation "Base" => unified cases edge scope
variable (tie : I → I → Topic → Prop)

abbrev World := {h // scope h}
abbrev Point := World scope × I
def copies (x : Point scope) := cases x.2
def localHistory (x : Point scope) := x.1.val x.2
def within (x z : Portfolio.Address (Point scope)) :=
  x.1.1 = z.1.1 ∧ edge (x.1.2,x.2) (z.1.2,z.2)
def repeatTie (x z : Point scope) := tie x.2 z.2

def simultaneous105 := across105 (copies cases scope) (within edge scope)
  (fun h => h = localHistory scope) (repeatTie scope tie)

def worldRanges := Portfolio.consistent (fun x => planOf (copies cases scope x))
  (augmented (copies cases scope) (within edge scope) (localHistory scope)) (localHistory scope)

theorem duplicate_baseline (live : ∃ h, scope h) :
    baseline (copies cases scope) (repeatTie scope tie) ↔ baseline cases tie := by
  obtain ⟨h,ok⟩ := live
  let loc : I → Point scope := fun i => (⟨h,ok⟩,i)
  constructor
  · rintro ⟨y,run,eq⟩
    exact ⟨fun i => y (loc i),fun i => run (loc i),fun i j => eq (loc i) (loc j)⟩
  rintro ⟨y,run,eq⟩
  exact ⟨fun x => y x.2,fun x => run x.2,fun x z => eq x.2 z.2⟩

theorem simultaneous_exact (live : ∃ h, scope h) :
    JointlyRealizable (simultaneous105 cases edge scope tie) ↔
      finiteSelections cases tie ∧ worldRanges cases edge scope := by
  unfold simultaneous105
  rw [across_exact _ _ (fun h => h = localHistory scope) _ ⟨_,rfl⟩,duplicate_baseline _ _ _ live,picks_iff,finite_iff]
  constructor
  · exact fun h => ⟨h.1,h.2 _ rfl⟩
  rintro ⟨sel,ranges⟩
  refine ⟨sel,?_⟩
  rintro _ rfl
  exact ranges

end Obligations.Audit.BookFill.Identity
