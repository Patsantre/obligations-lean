import Audit.BookVersionsJoint
namespace Obligations.Audit.BookFill.Versions
open Consistency Composition BookReadings BookChronology Identity Documents
open ParagraphFields BookPropagation
variable {P I : Type} [DecidableEq P] {r : Profile}

open BookSuretyPayment
abbrev Version (I P : Type) := I × Lawsuits String P
variable (ds : I → Identity.Case String P r) (tie : I → I → Topic → Prop)

def expanded (v : Version I P) := ds v.1
def repeatLinks (v w : Version I P) := tie v.1 w.1

def commonFields (x y : Portfolio.Address (Version I P)) :=
  x.2 = y.2 ∧ match x.2 with
    | .surviving => query (ds x.1.1) x.1.2 (paragraph .suit) =
        query (ds y.1.1) y.1.2 (paragraph .suit)
    | .untouched => x.1.1 = y.1.1
    | _ => (ds x.1.1).p = (ds y.1.1).p

def family := across105 (expanded ds) (commonFields ds) (fun h => h = Prod.snd) (repeatLinks tie)

theorem compatible : compatibleRanges (expanded ds) (commonFields ds) (fun h => h = Prod.snd) := by
  rintro h rfl
  apply (intervals_exact ..).mp
  refine ⟨Portfolio.lower (fun i => planOf (expanded ds i)) Prod.snd,
    fun x => ⟨Nat.le_refl _,limits _ _ _⟩,?_⟩
  rintro ⟨⟨i,xs⟩,k⟩ ⟨⟨j,ys⟩,l⟩ hit
  change (planOf (ds i)).low xs k = (planOf (ds j)).low ys l
  rcases hit with ⟨eq,h⟩ | ⟨hk,hl,e⟩
  · change k = l at eq
    subst l
    cases k <;> first
      | exact payment_fields _ _ _ _ h _ (by intro bad; cases bad) (by intro bad; cases bad)
      | exact same_lower _ _ _ _ h
      | (change i = j at h; subst j; rfl)
  change k = _ at hk
  change l = _ at hl
  subst k
  subst l
  exact same_lower _ _ _ _ e

theorem family_exact : JointlyRealizable (family ds tie) ↔ baseline ds tie := by
  rw [family,across_exact (expanded ds) _ (fun h => h = Prod.snd) _ ⟨_,rfl⟩,and_iff_left (compatible ds)]
  constructor
  · rintro ⟨x,ok,same⟩
    exact ⟨fun i => x (i,[]),fun i => ok (i,[]),fun i j => same (i,[]) (j,[])⟩
  rintro ⟨x,ok,same⟩
  exact ⟨fun i => x i.1,fun i => ok i.1,fun i j => same i.1 j.1⟩

end Obligations.Audit.BookFill.Versions
