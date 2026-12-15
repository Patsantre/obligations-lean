import Audit.BookVersionsRows
namespace Obligations.Audit.BookFill.Versions
open Consistency Composition BookReadings BookChronology Identity Documents
open ParagraphFields BookPropagation
variable {P I : Type} [DecidableEq P] {r : Profile}

variable [DecidableEq I] (docs : I → Inputs) (link : I → I → Topic → Bool)
local notation "Rows" => menus docs link
local notation "Conn" => fun i j k => link i j k = true

def read (o : Sheet I) (i : I) : Choice := ⟨o (i,.bank),o (i,.gross),o (i,.net)⟩

def write (x : I → Choice) : Sheet I := fun k => value (docs k.1) (x k.1) k.2

theorem row_exact (o : Sheet I) (i : I) (h : BookPropagation.fits Rows i o) :
    Documents.allowed (docs i) (read o i) ∧ ∀ j k, (i = j ∨ link i j (kind k) = true) →
      o (j,k) = value (docs i) (read o i) k := by
  obtain ⟨z,m,ok⟩ := h
  obtain ⟨x,yes,rfl⟩ := (member ..).mp m
  have all := (extends_line ..).mp ok
  have eq : read o i = x := by
    unfold read
    rw [all i .bank (.inl rfl),all i .gross (.inl rfl),all i .net (.inl rfl)]
    rfl
  rw [eq]
  exact ⟨yes,all⟩

theorem read_ok (o : Sheet I) (h : ∀ i, BookPropagation.fits Rows i o) :
    consistent docs (Conn) (read o) := by
  have atRow := fun i => row_exact docs link o i (h i)
  refine ⟨fun i => (atRow i).1,?_⟩
  intro i j
  have step (k : Axis) (e : link i j (kind k) = true) :
      value (docs i) (read o i) k = value (docs j) (read o j) k :=
    ((atRow i).2 j k (.inr e)).symm.trans ((atRow j).2 j k (.inl rfl))
  exact ⟨fun e => encoded_eq (step .award e),step .bank,
    fun e => Prod.ext (step .gross e) (step .net e)⟩

theorem write_ok (x : I → Choice) (ok : consistent docs (Conn) x) :
    ∀ i, BookPropagation.fits Rows i (write docs x) := by
  intro i
  refine ⟨_,(member ..).mpr ⟨x i,ok.1 i,rfl⟩,(extends_line ..).mpr ?_⟩
  rintro j k (rfl|e)
  · rfl
  have same := ok.2 i j
  cases k with
  | award => exact congrArg encode (same.1 e).symm
  | bank => exact (same.2.1 e).symm
  | gross => exact congrArg Prod.fst (same.2.2 e).symm
  | net => exact congrArg Prod.snd (same.2.2 e).symm

theorem exact_live : BookPropagation.live Rows ↔ ∃ x, consistent docs (Conn) x := by
  constructor
  · intro pass
    obtain ⟨o,h,_⟩ := BookPropagation.solve Rows (minimum _) (fun _ => 0) pass
      (closed_of_pairs _ _ (closed docs link))
    exact ⟨_,read_ok docs link o h⟩
  rintro ⟨x,h⟩
  exact necessary Rows _ (write_ok docs link x h)

end Obligations.Audit.BookFill.Versions
