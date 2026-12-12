import Audit.RepeatedSetoff

namespace Obligations.Audit.Repeated
open Paragraphs Consistency Composition

variable {I P : Type}

theorem consent [DecidableEq P] (a : I → Assessment (Novation.Deed P) Unit)
    (pairs : Pairwise (fun i => Witness (NovationConsentConsistency.model P) (a i))) :
    Together (NovationConsentConsistency.model P) a := by
  have one (s : Novation.Security P) :
      ∃ v, ∀ i, s.provider ≠ (a i).history.debtor → (a i).history.continues s (a i).knownThrough = v := by
    by_cases relevant : ∃ i, s.provider ≠ (a i).history.debtor
    · obtain ⟨i,h⟩ := relevant
      refine ⟨(a i).history.continues s (a i).knownThrough,?_⟩
      intro j g
      obtain ⟨o,l,r⟩ := pairs i j
      have left : (a i).history.continues s (a i).knownThrough = o s := l.2 () s _ ⟨h,rfl⟩
      have right : (a j).history.continues s (a j).knownThrough = o s := r.2 () s _ ⟨g,rfl⟩
      exact right.trans left.symm
    · exact ⟨.ok false,fun i h => False.elim (relevant ⟨i,h⟩)⟩
  refine ⟨fun s => (one s).choose,fun i => ⟨?_,?_⟩⟩
  · intro s h
    exact ((one s).choose_spec i h).symm.trans (NovationConsentConsistency.third_party _ _ _ h)
  · rintro _ s v ⟨h,rfl⟩
    exact (one s).choose_spec i h

abbrev Inputs (p : Paragraph) (args : (entry p).schema.Parameters) :=
  Assessment (instanceAt p args).History (instanceAt p args).Reading

def Support (p : Paragraph) (args : (entry p).schema.Parameters) (a : I → Inputs p args) : Prop :=
  ∀ h : p = ⟨.termination,3⟩, by
    subst p
    rcases args with ⟨P,eq,_⟩
    exact Posting.Supported (P := P) a

def needThree : Paragraph → Bool
  | ⟨.security,⟨19,_⟩⟩ | ⟨.security,⟨21,_⟩⟩ => true
  | _ => false

def Checks (p : Paragraph) (args : (entry p).schema.Parameters) (a : I → Inputs p args) :=
  let w := fun i => Witness (instanceAt p args).model (a i)
  if needThree p then Triples w else Pairwise w

def Sufficient (p : Paragraph) := ∀ args {I : Type} (a : I → Inputs p args), I →
  (∀ i, (instanceAt p args).model.admissible (a i)) →
  Support p args a → Checks p args a → Together (instanceAt p args).model a

private theorem unique (p : Paragraph) (det : Determined.Exact p) : Sufficient p := by
  intro args I a i valid _ checks
  have pairs : Pairwise (fun j => Witness (instanceAt p args).model (a j)) := by
    unfold Checks at checks
    dsimp only at checks
    split at checks
    · exact Triples.pairs checks
    · exact checks
  obtain ⟨o,w,_⟩ := pairs i i
  refine ⟨o,fun j => ?_⟩
  obtain ⟨v,l,r⟩ := pairs i j
  rw [det args _ (valid i) _ _ w l]
  exact r

private theorem posting : Sufficient ⟨.termination,3⟩ := by
  rintro ⟨P,eq,_⟩ I a i _ support pairs
  exact (Posting.joint_iff (P := P) a i).mpr ⟨pairs,support rfl⟩

private def extra : (p : Paragraph) → Option (PLift (Sufficient p))
  | ⟨.security,⟨4,_⟩⟩ => some ⟨fun _ _ a i valid _ => penalty a i valid⟩
  | ⟨.security,⟨11,_⟩⟩ => some ⟨fun _ _ a i _ _ => filing a i⟩
  | ⟨.security,⟨19,_⟩⟩ => some ⟨fun _ _ a i valid _ => losses a i valid⟩
  | ⟨.security,⟨21,_⟩⟩ => some ⟨fun _ _ a i _ _ => liability a i⟩
  | ⟨.termination,⟨3,_⟩⟩ => some ⟨posting⟩
  | ⟨.termination,⟨7,_⟩⟩ => some ⟨by
    rintro ⟨P,eq,_⟩ I a _ _ _ pairs
    exact consent (P := P) a pairs⟩
  | _ => none

private def cert (p : Paragraph) : Option (PLift (Sufficient p)) :=
  match Determined.proof p with
  | some h => some ⟨unique p h.down⟩
  | none => extra p

theorem coverage : ParagraphReview.paragraphs.all (fun p => (cert p).isSome) = true := rfl
example : (ParagraphReview.paragraphs.filter (fun p => !needThree p)).length = 103 := rfl

theorem sufficient (p : Paragraph) : Sufficient p := by
  have yes := List.all_eq_true.mp coverage p (ParagraphReview.covers p)
  cases e : cert p with
  | none => simp [e] at yes
  | some c => exact c.down

theorem joint_iff (p : Paragraph) (args : (entry p).schema.Parameters) (a : I → Inputs p args)
    (i : I) (valid : ∀ j, (instanceAt p args).model.admissible (a j)) :
    Together (instanceAt p args).model a ↔ Support p args a ∧ Checks p args a := by
  refine ⟨fun w => ⟨?_,?_⟩,fun h => sufficient p args a i valid h.1 h.2⟩
  · unfold Support
    intro e
    subst p
    rcases args with ⟨P,eq,_⟩
    exact Posting.necessary (P := P) a w
  · obtain ⟨o,h⟩ := w
    unfold Checks
    dsimp only
    split
    · exact fun i j k => ⟨o,h i,h j,h k⟩
    · exact fun i j => ⟨o,h i,h j⟩

theorem finite_support (p : Paragraph) (args : (entry p).schema.Parameters) (a : I → Inputs p args)
    (xs : List I) (all : ∀ i, i ∈ xs) : Support p args a := by
  unfold Support
  intro e
  subst p
  rcases args with ⟨P,eq,_⟩
  change Posting.Supported (P := P) a
  refine ⟨xs.bind (fun i => Posting.ids (P := P) (a i)),?_⟩
  intro i rule id n d _
  exact (member_bind ..).mpr ⟨i,all i,d.1⟩

theorem finite_iff (p : Paragraph) (args : (entry p).schema.Parameters) (a : I → Inputs p args)
    (i : I) (valid : ∀ j, (instanceAt p args).model.admissible (a j))
    (xs : List I) (all : ∀ j, j ∈ xs) :
    Together (instanceAt p args).model a ↔ Checks p args a := by
  rw [joint_iff p args a i valid]
  exact ⟨And.right,fun checks => ⟨finite_support p args a xs all,checks⟩⟩

end Obligations.Audit.Repeated
