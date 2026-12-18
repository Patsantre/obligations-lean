import DetailsLaw
import Catalog
namespace Ledger.Detail
open Audit Narrow
set_option autoImplicit false
set_option maxHeartbeats 4500000

abbrev Bundle := List Sheet
def decode : Sheet → Block
  | [] => ⟨[],[]⟩
  | vs::s => ⟨vs,s⟩

/-- Первые три показателя относятся к новому подробному документу.
Сравнения с форматом краткого документа размещены отдельно. -/
def decideFile (k : Guard) (policy : Alternatives) (v : Facts) (doc : Annex) : Sheet :=
  let vs := versions policy v
  [[bit (permitted k v vs),vs.length,bit (verify k v vs doc)],
    ((issue k v vs doc).map Data.values).getD []] ++ vs

def assess (k : Guard) (policy : Alternatives) : Bundle → Sheet
  | [v]::earlier::ds =>
    let doc := ds.map decode
    let paths := versions policy v
    [bit (literal k v paths earlier),bit (literal k v paths (flatten doc))] ::
      decideFile k policy v doc
  | _ => []

theorem control_only (k : Guard) (policy : Alternatives) (v : Facts) (x y : Sheet) (ds : Bundle) :
    (assess k policy ([v]::x::ds)).drop 1 = (assess k policy ([v]::y::ds)).drop 1 := rfl

theorem missing (k : Guard) (v : Facts) (vs : List Facts) (doc : Annex)
    (x : Facts) (hx : x ∈ vs) (hm : ∀ a ∈ doc, a.facts ≠ x) :
    verify k v vs doc = false := by
  cases h : verify k v vs doc
  · rfl
  obtain ⟨a,ha,e⟩ := ((check_iff ..).mp h).2.2 x hx
  exact False.elim (hm a ha e)

theorem extra_block (k : Guard) (v : Facts) (vs : List Facts) (doc : Annex)
    (a : Block) (ha : a ∈ doc) (outside : a.facts ∉ vs) :
    verify k v vs doc = false := by
  cases h : verify k v vs doc
  · rfl
  exact False.elim (outside (((check_iff ..).mp h).2.1 a ha).1)

theorem singleton (k : Guard) (v : Facts) (s : Sheet) :
    verify k v [v] [⟨v,s⟩] = true ↔ accepts (k v) s = true := by
  simp only [verify,permitted,conforms,List.all_cons,List.any_cons]
  cases k v <;> simp [admissible,accepts,List.isEmpty,List.contains,List.elem]
end Ledger.Detail
