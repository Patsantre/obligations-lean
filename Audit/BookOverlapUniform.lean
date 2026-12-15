import Audit.BookOverlapWorlds
namespace Obligations.Audit.BookFill.Identity
open Consistency Composition Paragraphs ParagraphSources RegistryIdentity BookReadings BookChronology
open BookSuretyPayment
variable {Id Party I : Type} [DecidableEq Id] [DecidableEq Party] {r : Profile}
variable (cases : I → Case Id Party r)
local notation "P" => fun i => planOf (cases i)
variable (edge : Portfolio.Links I) (scope : (I → Lawsuits Id Party) → Prop)
local notation "Base" => unified cases edge scope
variable (tie : I → I → Topic → Prop)

theorem low_ranges (ok : ∀ h, scope h → ∀ x z, edge x z →
    Portfolio.lower P h x = Portfolio.lower P h z) : worldRanges cases edge scope := by
  apply (intervals_exact ..).mp
  refine ⟨Portfolio.lower (fun x => planOf (copies cases scope x)) (localHistory scope),
    fun x => ⟨Nat.le_refl _,limits _ _ _⟩,?_⟩
  rintro ⟨⟨a,i⟩,k⟩ ⟨⟨b,j⟩,l⟩ hit
  rcases hit with ⟨eq,h⟩ | ⟨e,f,eq⟩
  · change a = b at eq
    subst b
    exact ok a.val a.property (i,k) (j,l) h
  change k = _ at e
  change l = _ at f
  subst k
  subst l
  exact same_lower (cases i) (cases j) (a.val i) (b.val j) eq

theorem uniform_iff (live : ∃ h, scope h)
    (ok : ∀ h, scope h → ∀ x z, edge x z → Portfolio.lower P h x = Portfolio.lower P h z) :
    JointlyRealizable (simultaneous105 cases edge scope tie) ↔ baseline cases tie := by
  rw [simultaneous_exact _ _ _ _ live,and_iff_left (low_ranges cases edge scope ok),
    picks_iff,finite_iff]

theorem uniform_original (facts : consistentFacts cases (fun _ => [])) :
    JointlyRealizable (simultaneous105 cases (links cases) (consistentFacts cases) tie) ↔
      JointlyRealizable (together105 cases tie) := by
  rw [uniform_iff _ _ _ _ ⟨_,facts⟩ (shared_lower cases),baseline_iff _ _ facts]

theorem projects (live : ∃ h, scope h)
    (joint : JointlyRealizable (simultaneous105 cases edge scope tie)) :
    JointlyRealizable (across105 cases edge scope tie) := by
  obtain ⟨sel,ranges⟩ := (simultaneous_exact _ _ _ _ live).mp joint
  apply assemble_across
  · intro h ok
    let atH : Portfolio.Address I → Portfolio.Address (Point scope) :=
      fun x => ((⟨h,ok⟩,x.1),x.2)
    obtain ⟨n,bound,same⟩ := (intervals_exact ..).mpr ranges
    apply (intervals_exact ..).mp
    refine ⟨fun x => n (atH x),fun x => bound (atH x),?_⟩
    intro x z hit
    apply same
    exact hit.elim (fun d => .inl ⟨rfl,d⟩) (fun d => .inr d)
  exact (picks_iff ..).mpr ((finite_iff ..).mpr sel)

end Obligations.Audit.BookFill.Identity
