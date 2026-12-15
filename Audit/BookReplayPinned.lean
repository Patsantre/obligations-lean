import Audit.BookReplayBank
namespace Obligations.Audit.BookFill.Identity
open Consistency Composition Paragraphs ParagraphSources RegistryIdentity BookReadings BookChronology
open BookSuretyPayment
variable {Id Party I : Type} [DecidableEq Id] [DecidableEq Party] {r : Profile}
open ChargeTests (requiresDelta)

structure Controlled (d : Case String String sarbash) (n : Int) : Prop where
  penalty : ∀ y, runAt d [] y → triple d y .penalty = some (some 16)
  bank : bankFacts d
  observed : requiresDelta d n
  low : 0 ≤ n

def determinedPicks (n : Int) := picks (some 16) (splitFor n) (0,0)

theorem one_choice (d : Case String String sarbash) (n : Int) (ok : Controlled d n)
    (x : Picks) : x ∈ menu d ↔ x = determinedPicks n := by
  have one : ∀ t, t ∈ menu d → t = determinedPicks n := by
    intro t h
    obtain ⟨y,w,eq⟩ := (menu_exact ..).mp h
    obtain ⟨left,right⟩ := bank_pinned d n ok.bank ok.observed y w
    funext k
    apply Option.some.inj
    rw [← eq]
    cases k
    · exact ok.penalty y w
    · exact left
    exact right
  refine ⟨one x,?_⟩
  intro eq
  obtain ⟨z,h⟩ := nonempty_menu d
  rw [eq,← one z h]
  exact h

variable (ds : I → Case String String sarbash) (delta : I → Int) (tie : I → I → Topic → Prop)

theorem controlled_exact (ok : ∀ i, Controlled (ds i) (delta i))
    (facts : consistentFacts ds (fun _ => [])) :
    JointlyRealizable (together105 ds tie) ↔
      ∀ i j, tie i j .distribution → delta i = delta j := by
  rw [choices_exact ds tie facts]
  constructor
  · rintro ⟨x,mem,same⟩ i j link
    have question : query (ds i) [] (topic .distribution) = query (ds j) [] (topic .distribution) :=
      (ok i).bank.1.trans (ok j).bank.1.symm
    have e := same i j .distribution ⟨link,question⟩
    rw [(one_choice _ _ (ok i) _).mp (mem i),(one_choice _ _ (ok j) _).mp (mem j)] at e
    have banks : (delta i).toNat = (delta j).toNat :=
      congrArg IndependentGuarantee.BeneficiaryLiability.Shares.bank e
    exact (Int.toNat_of_nonneg (ok i).low).symm.trans
      ((congrArg Int.ofNat banks).trans (Int.toNat_of_nonneg (ok j).low))
  intro same
  refine ⟨fun i => determinedPicks (delta i),fun i => (one_choice _ _ (ok i) _).mpr rfl,?_⟩
  intro i j k link
  cases k
  · rfl
  · exact congrArg splitFor (same i j link.1)
  rfl

end Obligations.Audit.BookFill.Identity
