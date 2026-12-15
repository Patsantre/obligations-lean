import Audit.BookDiagnosisMinimal
import Audit.BookCoherenceDirected
import Audit.BookBankGapTests
namespace Obligations.Audit.BookDiagnosis
open Consistency Composition Paragraphs ParagraphFields RegistryIdentity BookReadings
open BookCoherence (World answers)
open ParagraphReview (paragraphs covers)
open BookJointChoice (mem_cat)
set_option maxRecDepth 8192
set_option maxHeartbeats 2500000
variable {I C E H K T : Type} {V : K → Type}
variable (refs : I → Reference C E) (p : Plan refs H K V)
  (tag : Assessment H Unit → K → T) (scope : Assessment H Unit → Prop)
local notation "A" => Assessment H Unit
local notation "W" => World refs p T
local notation "Req" => Subtype scope × I

theorem one (r : Profile) (b : A) (i : I) (base : Outcome K V)
    (v : validAt refs p b r) (on : p.active i b = true)
    (alone : ∀ j, (refs j).number = (refs i).number → j = i) :
    possible refs p tag (fun u => u = b) r [(refs i).number] := by
  letI := Classical.propDecidable
  let s := index refs i
  let d := data refs p
  let t := inputs refs d (assess b r) s
  obtain ⟨x,h⟩ := (localAt refs d s).registered.realizable (entry (number refs s)).proved t (v i on).1
  let fields : Outcome K V := fun k => (p.write i x k).getD (base k)
  let chosen : ∀ z, Option (Answer refs d z) := fun z => if e : s = z then some (e ▸ x) else none
  let w : W := fun k => IdentityCompact.combine refs d fields chosen k.1
  refine ⟨w,?_⟩
  rintro ⟨⟨u,hu⟩,j⟩ m
  change u = b at hu
  subst u
  have eq : j = i := alone j (by simpa using m)
  subst j
  refine ⟨on,v i,fun _ => ⟨x,?_,h,?_⟩⟩
  · change chosen s = some x
    simp [chosen]
  · intro k y hit
    change fields k = y
    change p.write i x k = some y at hit
    simp [fields,hit]

namespace Bank
open BookBankGap (Case Field input refs plan valid passes test_exact)
variable (c : Case) (delta : Int) (profile : Profile)
def mark (_ : Assessment Unit Unit) (_ : Field) := ()
def scopeOf (b : Assessment Unit Unit) := b = input c
def pair : Group := [⟨.security,19⟩,⟨.security,21⟩]
local notation "R" => BookBankGap.refs c
local notation "P" => plan c (some delta)
local notation "Sol" => possible R P mark (scopeOf c) profile

theorem pair_iff : Sol pair ↔ passes c delta = true := by
  have dirs : BookCoherence.directed R P profile (scopeOf c) := by
    rintro b (hb : b = input c) u (hu : u = input c)
    subst b;subst u
    exact ⟨_,rfl,fun i h => ⟨h,rfl⟩,fun i h => ⟨h,rfl⟩⟩
  rw [test_exact c delta profile]
  change Sol pair ↔ works R P (scopeOf c) profile
  rw [← BookCoherence.directed_iff R P mark profile _ dirs (fun _ => 0),
    ← BookGround.exact R P mark profile (scopeOf c) ⟨input c,rfl⟩ (fun _ _ _ => rfl),
    ← all105 R P mark (scopeOf c) profile ⟨input c,rfl⟩]
  constructor
  · rintro ⟨w,h⟩
    exact ⟨w,fun q _ => h q (by cases q.2; exact List.mem_cons_self ..;exact .tail _ (.head _))⟩
  · exact weaken R P mark _ profile (fun _ _ => covers _)

theorem isolated (i : Bool) : Sol [(R i).number] := by
  apply one R P mark profile (input c) i (fun _ => 0) (valid c (some delta) profile) rfl
  intro j he
  have h := congrArg (fun u : Paragraph => u.2.val) he
  cases i <;> cases j <;> first | rfl | cases h

theorem smallest : minimal R P mark (scopeOf c) profile pair ↔ passes c delta = false := by
  rw [← Bool.not_eq_true,← pair_iff]
  refine ⟨And.left,fun bad => ⟨bad,?_⟩⟩
  intro a m
  rcases List.mem_cons.mp m with e|m
  · subst a
    obtain ⟨w,h⟩ := isolated c delta profile true
    refine ⟨w,?_⟩
    intro q mem ne
    exact h q ((List.mem_cons.mp mem).resolve_left ne)
  · rcases List.mem_cons.mp m with e|m
    · subst a
      obtain ⟨w,h⟩ := isolated c delta profile false
      refine ⟨w,?_⟩
      intro q mem ne
      apply h
      rcases List.mem_cons.mp mem with x|t
      · exact List.mem_cons.mpr (.inl x)
      · exact False.elim (ne (by simpa using t))
    · cases m

theorem gap :
    minimal (BookBankGap.refs BookBankGap.unresolved) (plan BookBankGap.unresolved (some delta))
      mark (scopeOf BookBankGap.unresolved) profile pair ↔
      delta < -11 ∨ (-8 < delta ∧ delta < -3) ∨ 0 < delta := by
  rw [smallest,← Bool.not_eq_true,test_exact _ _ sarbash,BookBankGap.two_intervals]
  omega

theorem outside :
    minimal (BookBankGap.refs BookBankGap.actual) (plan BookBankGap.actual (some delta))
      mark (scopeOf BookBankGap.actual) profile pair ↔ delta < 0 ∨ 30 < delta := by
  rw [smallest,← Bool.not_eq_true,test_exact _ _ sarbash,BookBankGap.actual_range]
  omega
end Bank
end Obligations.Audit.BookDiagnosis
