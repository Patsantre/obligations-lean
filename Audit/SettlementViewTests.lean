import Audit.SettlementViews

namespace Obligations.Audit.SettlementViewTests
open Consistency Composition LocalVariants RegistryViews SettlementPaths SettlementExtension
open SettlementViews SettlementSearchTests SettlementReview
variable (b : Basis) (paid : Nat) (a : Date) (start finish : Option Nat)

theorem separate (ok : Valid b a) :
    (∃ locals, Witness (RegistryModel.model
      (copies (V := fun _ => Option Nat) (app b paid)) (Valid b)) a
      (target start finish,locals)) ↔
      start ∈ totals b a ∧ ∃ v ∈ totals b a, finish = remaining paid v := by
  rw [RegistryModel.witness_iff]
  constructor
  · intro rows
    obtain ⟨x,l,h⟩ := rows ((),false) trivial
    obtain ⟨y,r,e⟩ := rows ((),true) trivial
    exact ⟨(totals_iff _ _ ok _).mpr ⟨x,l,(h false _ rfl).symm⟩,
      b.value y,(totals_iff _ _ ok _).mpr ⟨y,r,rfl⟩,e true _ rfl⟩
  rintro ⟨left,v,right,rfl⟩ ⟨_,i⟩ _
  obtain ⟨x,l,rfl⟩ := (totals_iff _ _ ok _).mp left
  obtain ⟨y,r,rfl⟩ := (totals_iff _ _ ok _).mp right
  cases i
  · refine ⟨x,l,?_⟩
    intro k s h
    cases k <;> first | contradiction | exact Option.some.inj h
  refine ⟨y,r,?_⟩
  intro k s h
  cases k <;> first | contradiction | exact Option.some.inj h

def rejects (r : SettlementReview.Record) (x y : Nat) :=
  let u := basis r
  let ns := totals u date
  (some x ∈ ns ∧ some y ∈ ns) ∧
    errors u 1 date (some x) (some (y-1)) = [()] ∧
    errors u 1 date (some x) (some (x-1)) = []

theorem four :
    rejects (.award (penalty 5 2) .bookGap) 2 4 ∧
    rejects filed 4 7 ∧ rejects losses 2 4 ∧ rejects charge 50 90 := by
  unfold rejects
  decide

theorem gap :
    errors (basis penny) 1 date none none = [] ∧
    errors (basis penny) 1 date none (some 0) = [()] ∧
    errors (basis penny) 1 date (some 0) (some 0) = [()] := ⟨rfl,rfl,rfl⟩

end Obligations.Audit.SettlementViewTests
