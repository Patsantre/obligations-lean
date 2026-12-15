import Audit.BookOrderCompactEnum
import Audit.BookOrderFormCommonUnionCalendarCourtExplain
namespace Obligations.Audit.FiniteConsistency
open BookFill BookFill.Sales BookFill.Sales.Timed BookFill.Sales.Timed.OrderAudit
open Timeline Timeline.Slices Timeline.Slices.Vouchers
open FromForm FromForm.Common FromForm.Common.Union.Calendar
open FromForm.Common.Union.Calendar.Court FromForm.Common.Union.Calendar.Court.Recovered

variable {P B J Q : Type} [DecidableEq P] [DecidableEq B]

structure Dossier (P B : Type) [DecidableEq P] [DecidableEq B] where
  Index : Type
  rows : List (Notice String)
  courts : Index → List (Certified P)
  parts : Index → FromForm.Common.Union.Calendar.File P
  req : Index → Request P B
  ids : List Index
  cover : ∀ i, i ∈ ids
  positions : Index → Position P
  extra : List (Offer P)
  face : DebtId → Nat
  evidence : List (Sketch P) ⊕ List (List (Marked P))

variable (d : Dossier P B)

def realizations (vs : List (Voucher P)) :=
  (match d.evidence with
   | .inl ss => aligned agrees ss (vs.map Voucher.ref)
   | .inr versions => ∃ ms ∈ versions, aligned compatible ms vs) ∧
  realizable d.rows d.courts d.parts d.req d.ids d.positions d.extra d.face vs

def outcomes := match d.evidence with
  | .inl ss => (witnesses d.rows d.courts d.parts d.req d.ids d.cover d.positions d.extra
    d.face ss).map answer
  | .inr versions => (alternatives d.rows d.courts d.parts d.req d.ids d.cover d.positions d.extra
    d.face versions).map answer

theorem outcomes_exact (x : Amounts) :
    x ∈ outcomes d ↔ ∃ vs, realizations d vs ∧ answer vs = x := by
  unfold outcomes realizations
  cases d.evidence with
  | inl ss => simp only [Recovered.joint105,and_assoc]
  | inr versions => simp only [List.mem_map,alternatives105,Recovered.observed]

variable (files : J → Dossier P B) (rule : Q → (J → Amounts) → Prop)

def unified := ∃ docs : J → List (Voucher P), (∀ j, realizations (files j) (docs j)) ∧
  ∀ q, rule q (fun j => answer (docs j))

theorem unified_exact : unified files rule ↔
    ∃ f, permitted (fun j => outcomes (files j)) f ∧ ∀ q, rule q f := by
  constructor
  · rintro ⟨docs,ok,h⟩
    exact ⟨_,fun j => (outcomes_exact ..).mpr ⟨_,ok j,rfl⟩,h⟩
  rintro ⟨f,p,h⟩
  have pick (j : J) := (outcomes_exact ..).mp (p j)
  let docs := fun j => Classical.choose (pick j)
  have e : (fun j => answer (docs j)) = f :=
    funext fun j => (Classical.choose_spec (pick j)).2
  refine ⟨docs,fun j => (Classical.choose_spec (pick j)).1,?_⟩
  rw [e]
  exact h

end Obligations.Audit.FiniteConsistency
