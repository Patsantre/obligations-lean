import Audit.WireConsistency
import Audit.JointComposition
namespace Obligations.Audit.BookSite
open Consistency Composition

open PlaceOfPerformance
variable {P A L : Type}

/-- Для движимой вещи перевозку проверяем до предпринимательского склада.
Знание касается момента возникновения обязательства. -/
structure Goods (L : Type) where
  firstCarrier : Option L
  business : Bool
  site : L
  known : Bool

def kind (g : Goods L) : Kind L :=
  match g.firstCarrier with
  | some p => .withCarriage p
  | none => if g.business then .businessGoods g.site g.known else .other

variable (d : Obligation P A) (address : P → L) (g : Goods L)

theorem goods_place :
    initialPlace d address (kind g) =
      g.firstCarrier.getD (if g.business && g.known then g.site else address d.debtor) := by
  cases h : g.firstCarrier <;> cases b : g.business <;> cases k : g.known <;>
    simp [kind,h,b,k,initialPlace]

theorem warehouse_gap :
    initialPlace d address (kind {g with known := true}) ≠
      initialPlace d address (kind {g with known := false}) ↔
      g.firstCarrier = none ∧ g.business = true ∧ g.site ≠ address d.debtor := by
  rw [goods_place,goods_place]
  cases h : g.firstCarrier <;> cases b : g.business <;> simp [h,b]

theorem delivery (site : L) :
    initialPlace d address (kind g) (some (.contract,site)) = site := rfl

theorem six (site : L) :
    initialPlace d address (.immovable site) = site ∧
    initialPlace d address (.withCarriage site) = site ∧
    initialPlace d address (.businessGoods site true) = site ∧
    initialPlace d address .cash = address d.creditor ∧
    initialPlace d address (.wire site) = site ∧
    initialPlace d address .other = address d.debtor :=
  ⟨rfl,rfl,rfl,rfl,rfl,rfl⟩

/-- Специальные указания уже отобраны по применимости и приоритету.
Нельзя произвольно выбирать одно из двух несогласованных мест. -/
abbrev Evidence (L : Type) := Source → Option L
variable (k : Kind L) (e : Evidence L)
def resolves (p : L) :=
  (∀ s x, e s = some x → initialPlace d address k (some (s,x)) = p) ∧
  ((∀ s, e s = none) → initialPlace d address k = p)

def collision := ∃ i j x y, e i = some x ∧ e j = some y ∧ x ≠ y

theorem exists_place : (∃ p, resolves d address k e p) ↔ ¬ collision e := by
  constructor
  · rintro ⟨p,h,_⟩ ⟨i,j,x,y,a,b,ne⟩
    exact ne ((show x = p from h i x a).trans (show y = p from h j y b).symm)
  intro no
  by_cases hit : ∃ i x, e i = some x
  · obtain ⟨i,x,h⟩ := hit
    exact ⟨x,fun j y b => Classical.byContradiction fun ne => no ⟨j,i,y,x,b,h,ne⟩,
      fun empty => by cases (empty i).symm.trans h⟩
  exact ⟨_,fun j y b => (hit ⟨j,y,b⟩).elim,fun _ => rfl⟩

theorem one_place (x y : L) (a : resolves d address k e x) (b : resolves d address k e y) : x = y := by
  by_cases hit : ∃ i p, e i = some p
  · obtain ⟨i,p,h⟩ := hit
    exact (a.1 i p h).symm.trans (b.1 i p h)
  have empty (i : Source) : e i = none := by
    cases h : e i with
    | none => rfl
    | some p => exact (hit ⟨i,p,h⟩).elim
  exact (a.2 empty).symm.trans (b.2 empty)

end Obligations.Audit.BookSite
