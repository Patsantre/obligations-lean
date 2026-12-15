import Audit.BookReplayScope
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
local notation "U" => index R (paragraph Tag.suit,())
local notation "M" => registry R (BookColumns.plan R W) (domain (histories d.cut d.day) r)
local notation "L" => fun xs => lo d.amount (summaryOf d.out d.cut d.day xs)
open IndependentGuarantee.BeneficiaryLiability (Shares)

abbrev Picks := (k : Topic) → AnswerType k
def picks (p : Option Nat) (s : Shares) (v : Nat × Nat) : Picks
  | .penalty => p
  | .distribution => s
  | .liability => v

def candidates : List Picks :=
  (pool d .penalty).bind fun p =>
    (pool d .distribution).bind fun s => (pool d .liability).map (picks p s)

def feasible (x : Picks) := ∃ y, runAt d [] y ∧ ∀ k, triple d y k = some (x k)

theorem covered (y : (planOf d).Result) (base : runAt d [] y) :
    ∃ x ∈ candidates d, ∀ k, triple d y k = some (x k) := by
  obtain ⟨p,hp,ep⟩ := in_pool d y base .penalty
  obtain ⟨s,hs,es⟩ := in_pool d y base .distribution
  obtain ⟨v,hv,ev⟩ := in_pool d y base .liability
  refine ⟨picks p s v,(Composition.member_bind ..).mpr ⟨p,hp,(Composition.member_bind ..).mpr ⟨s,hs,List.mem_map.mpr ⟨v,hv,rfl⟩⟩⟩,?_⟩
  intro k
  cases k
  · exact ep
  · exact es
  exact ev

noncomputable def menu : List Picks :=
  let _ : DecidablePred (feasible d) := fun _ => Classical.propDecidable _
  (candidates d).filter fun x => decide (feasible d x)

theorem menu_exact (x : Picks) : x ∈ menu d ↔ feasible d x := by
  have necessary : feasible d x → x ∈ candidates d := by
    rintro ⟨y,h,eq⟩
    obtain ⟨z,mem,same⟩ := covered d y h
    have e : x = z := funext fun k => Option.some.inj ((eq k).symm.trans (same k))
    exact e.symm ▸ mem
  simp only [menu,List.mem_filter,decide_eq_true_eq]
  exact ⟨And.right,fun h => ⟨necessary h,h⟩⟩

theorem nonempty_menu : ∃ x, x ∈ menu d := by
  obtain ⟨y,w⟩ := d.good.2 ((A) []) ⟨rfl,rfl⟩
  obtain ⟨z,v,_,reg⟩ := regularize d [] y w
  obtain ⟨x,_,eq⟩ := covered d z ⟨v,reg⟩
  exact ⟨x,(menu_exact d _).mpr ⟨z,⟨v,reg⟩,eq⟩⟩

end Obligations.Audit.BookFill.Identity
