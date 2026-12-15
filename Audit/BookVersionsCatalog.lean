import Audit.BookVersionsPolicyBook
namespace Obligations.Audit.BookFill.Versions
open Consistency Composition BookReadings BookChronology Identity Documents
open ParagraphFields BookPropagation
variable {P I : Type} [DecidableEq P] {r : Profile}

open Origin Sales.Timed Paragraphs ParagraphSources BookSuretyPayment
namespace Catalog
variable {D : Type _} (src : D → Source P r) (lock : D → Prop)

def frozen (i : D) := lock i ∨ (src i).court.terms.record ≠ none

def lossKey (s : Source P r) := query s.book [] bank20

def courtroom := ∀ i j, courtFacts (src i) = courtFacts (src j) →
  frozen src lock i → frozen src lock j → (src i).penalty = (src j).penalty

def banking := ∀ i j n m, lossKey (src i) = lossKey (src j) →
  (src i).difference = some n → (src j).difference = some m →
  n + (fee (src i) : Int) = m + (fee (src j) : Int)

def ready := (∀ i, anchored (src i)) ∧ ∀ i, ¬frozen src lock i → adjustable (src i)

def recorded (k : Question) (x : Option Nat) :=
  ∃ i, courtFacts (src i) = k ∧ frozen src lock i ∧ (src i).penalty = x

def observed (k : Question) (v : Int) :=
  ∃ i n, lossKey (src i) = k ∧ (src i).difference = some n ∧ n + (fee (src i) : Int) = v

noncomputable def derive : PolicyByFacts :=
  letI : ∀ k, Decidable (∃ x, recorded src lock k x) := fun _ => Classical.propDecidable _
  letI : ∀ k, Decidable (∃ v, observed src k v) := fun _ => Classical.propDecidable _
  ⟨fun k => if h : ∃ x, recorded src lock k x then h.choose
            else (defaultPolicy P r).court k,
   fun k => if h : ∃ v, observed src k v then h.choose.toNat else 0⟩

theorem keep_award (agree : courtroom src lock) (i) (held : frozen src lock i) :
    (src i).penalty = (derive src lock).court (courtFacts (src i)) := by
  have h : ∃ x, recorded src lock (courtFacts (src i)) x := ⟨_,i,rfl,held,rfl⟩
  simp only [derive,dif_pos h]
  obtain ⟨j,e,b,p⟩ := h.choose_spec
  exact (agree i j e.symm held b).trans p

theorem keep_share (agree : banking src) (i) (n) (hit : (src i).difference = some n) :
    (derive src lock).bank (lossKey (src i)) = (n + (fee (src i) : Int)).toNat := by
  have h : ∃ v, observed src (lossKey (src i)) v := ⟨_,i,n,rfl,hit,rfl⟩
  simp only [derive,dif_pos h]
  obtain ⟨j,m,e,f,p⟩ := h.choose_spec
  exact congrArg Int.toNat (p.symm.trans (agree j i m n e f hit))

end Catalog

end Obligations.Audit.BookFill.Versions
