import Audit.BookSparseFinite
namespace Obligations.Audit.BookFill.Sparse
open Consistency Composition Paragraphs ParagraphSources RegistryIdentity BookReadings
open Identity Versions ParagraphFields
set_option maxHeartbeats 800000
variable {I K : Type} {V : K → Type}

variable (rows : I → Entry K V) (keep : Question → Prop) (base : Question → Reply)
local notation "Q" => fun i => Entry.ask (rows i)

variable (on : I → Prop)
theorem to_sheet (ok : sound base) (h : solves rows keep base on) :
    ∃ o, ∀ i, on i → holds rows keep base i o := by
  obtain ⟨g,out,_,agree,all⟩ := h
  letI := Classical.propDecidable
  let f (b : Question) := if pinned keep b then base b else g b
  let o : Sheet rows := fun
    | .inl k => out k
    | .inr i => decode ((Q) i) (f ((Q) i))
  refine ⟨o,?_⟩
  intro i hi
  obtain ⟨x,wx,gx,fit⟩ := all i hi
  have found : ∃ y, Legal ((Q) i) y ∧ f ((Q) i) = put ((Q) i) y ∧
      (rows i).write x = (rows i).write y := by
    by_cases fix : LocalVariants.fixed ((Q) i).q = true
    · obtain ⟨y,wy,byEq⟩ := ok _ (rows i).valid
      have pin : pinned keep ((Q) i) := .inr fix
      exact ⟨y,wy,(if_pos pin).trans byEq,(rows i).invariant _ _ wx wy
        (LocalVariants.fixed_same _ fix _ _ _ _ (rows i).valid wx wy)⟩
    refine ⟨x,wx,?_,rfl⟩
    by_cases pin : pinned keep ((Q) i)
    · exact (if_pos pin).trans ((agree _ (pin.resolve_right fix)).symm.trans gx)
    exact (if_neg pin).trans gx
  obtain ⟨y,wy,fy,eq⟩ := found
  refine ⟨y,wy,fun pin => (if_pos pin).symm.trans fy,(split ..).mpr ⟨?_,?_⟩⟩
  · rw [← eq]; exact fit
  intro j same
  change decode _ (f ((Q) j)) = _
  rw [← fy, same]

theorem from_sheet (ok : sound base) (o : Sheet rows)
    (all : ∀ i, on i → holds rows keep base i o) : solves rows keep base on := by
  let x := fun i : Subtype on => (all i.val i.property).choose
  have spec (i : Subtype on) := (all i.val i.property).choose_spec
  let ask := fun i : Subtype on => (Q) i.val
  let give := fun i : Subtype on => put (ask i) (x i)
  have same (i j) (eq : ask i = ask j) : give i = give j := by
    have a := ((split ..).mp (spec i).2.2).2 j.val eq
    have b := ((split ..).mp (spec j).2.2).2 j.val rfl
    exact decode_unique eq (x i) (x j) (a.symm.trans b)
  obtain ⟨f,safe,hit⟩ := extend_rule ask give same (fun i => ⟨x i,(spec i).1,rfl⟩)
  letI := Classical.propDecidable
  let g (b : Question) := if keep b then base b else f b
  refine ⟨g,ledger rows o,?_,fun b h => if_pos h,?_⟩
  · intro b v
    dsimp only [g]
    split
    · exact ok b v
    exact safe b v
  intro i h
  let j : Subtype on := ⟨i,h⟩
  refine ⟨x j,(spec j).1,?_,((split ..).mp (spec j).2.2).1⟩
  dsimp only [g]
  split
  · rename_i kept
    exact (spec j).2.1 (.inl kept)
  exact hit j

end Obligations.Audit.BookFill.Sparse
