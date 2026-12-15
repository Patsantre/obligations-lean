import Audit.CreditMoneyLinked

namespace Obligations.Audit.CreditMoneyCatalog
open Discharge BatchCounterBands Surety Consistency
variable {P : Type}

abbrev Key (P : Type) := Target String P

def optional : Option (Key P) → List (Key P)
  | none => []
  | some k => [k]

def extra : Forgiveness.Coverage P String → List (Key P)
  | .wholeFamily => []
  | .named legs => legs.map Leg.target
  | .sum _ parts => parts.principal ::
      (optional parts.costs ++ optional parts.interest ++ optional parts.sanction)

def release (r : Forgiveness.Release P String) :=
  r.main :: (r.accessories ++ extra r.coverage ++ optional (r.conditionalOnPayment.map Prod.fst))

def document : Forgiveness.Document P String → List (Key P)
  | .single r => release r
  | .mutual _ l r => release l ++ release r

def references (b : Book String P) (vs : List (Posting P)) :=
  b.duties.map Duty.target ++ b.records.map Record.target ++ b.proofs.map Proof.target ++
    b.pacts.bind (fun p => p.legs.map Leg.target) ++ b.releases.bind document ++ vs.map Posting.target

theorem member (b : Book String P) (vs : List (Posting P)) (k : Key P) :
    k ∈ references b vs ↔
      (∃ d ∈ b.duties, d.target = k) ∨ (∃ r ∈ b.records, r.target = k) ∨
      (∃ p ∈ b.proofs, p.target = k) ∨ (∃ p ∈ b.pacts, ∃ l ∈ p.legs, l.target = k) ∨
      (∃ r ∈ b.releases, k ∈ document r) ∨ (∃ v ∈ vs, v.target = k) := by
  simp only [references,ChoiceLossBook.mem_append,Composition.member_bind,List.mem_map,or_assoc]

variable [DecidableEq P]
structure Slice (P : Type) [DecidableEq P] where
  book : Book String P
  time : Moment
  posts : List (Posting P)
  law : BatchCounterCredit.law book time posts

def distinct : List (Key P) → List (Key P)
  | [] => []
  | k::ks => if k ∈ ks then distinct ks else k :: distinct ks

theorem kept (k : Key P) (ks : List (Key P)) : k ∈ distinct ks ↔ k ∈ ks := by
  induction ks with
  | nil => rfl
  | cons j js ih =>
    rw [distinct,List.mem_cons]
    split
    · rename_i h
      rw [ih]
      exact ⟨Or.inr,fun x => x.elim (fun e => e.symm ▸ h) id⟩
    rw [List.mem_cons,ih]

def keys (xs : List (Slice P)) := distinct (xs.bind fun x => references x.book x.posts)

theorem covered (xs : List (Slice P)) (k : Key P) :
    k ∈ keys xs ↔ ∃ x ∈ xs, k ∈ references x.book x.posts := by
  rw [keys,kept,Composition.member_bind]

abbrev Index (ks : List (Key P)) := {k // k ∈ ks}

def ids : (ks : List (Key P)) → List (Index ks)
  | [] => []
  | k::ks => ⟨k,.head _⟩ :: (ids ks).map fun i => ⟨i.val,.tail _ i.property⟩

theorem all (ks : List (Key P)) : ∀ i : Index ks, i ∈ ids ks := by
  induction ks with
  | nil => rintro ⟨k,h⟩; contradiction
  | cons k ks ih =>
    rintro ⟨j,h⟩
    rw [ids,List.mem_cons]
    rcases List.mem_cons.mp h with rfl|e
    · exact .inl rfl
    exact .inr (List.mem_map.mpr ⟨⟨j,e⟩,ih _,rfl⟩)

theorem values (ks : List (Key P)) : (ids ks).map Subtype.val = ks := by
  induction ks with
  | nil => rfl
  | cons k ks ih =>
    rw [ids,List.map_cons,List.map_map]
    exact congrArg (k :: ·) ih

end Obligations.Audit.CreditMoneyCatalog
