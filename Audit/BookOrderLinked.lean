import Audit.BookOrderCheck
namespace Obligations.Audit.BookFill.Sales.Timed.OrderAudit
open Consistency Composition BookReadings BookChronology Identity Events Surety Origin
variable {P I K : Type} [DecidableEq P]
variable {a : Archive P} {rows : List (Notice String)}
variable (ds : I → Draft a rows) (key : I → Lot → K) (policy : Policy P)
variable (vs : I → Input P)

def linked := ∀ i, ∃ p, parse a.journal rows (vs i) = some ⟨p,(ds i).data,(ds i).gross⟩ ∧
  (vs i).deal = (ds i).deal

theorem projected (ok : linked ds vs) (i : I) (f : K → Bool) :
    confirms a.journal rows (vs i) (key i) f ↔ accepts (observations ds key i) f := by
  obtain ⟨p,read,same⟩ := ok i
  rw [read_back _ _ _ _ _ _ read]
  simp only [observations,observe,observed,same]

variable [DecidableEq K] (ids : List I)

theorem read105 (ok : linked ds vs) (cover : ∀ i, i ∈ ids) :
    verify a.journal rows vs key ids = some true ↔ certifiedAll ds key := by
  rw [verify_exact,realization]
  exact ⟨fun ⟨f,h⟩ => ⟨f,fun i => (projected _ _ _ ok i f).mp (h i (cover i))⟩,
    fun ⟨f,h⟩ => ⟨f,fun i _ => (projected _ _ _ ok i f).mpr (h i)⟩⟩

theorem shared105 (ok : linked ds vs) (cover : ∀ i, i ∈ ids) (link : I → I → Prop) :
    shared ds key policy link ↔
      verify a.journal rows vs key ids = some true ∧ Fixed.consistent link (proposed ds policy) := by
  rw [shared_exact,read105 _ _ _ _ ok cover,realization]

theorem global (ok : linked ds vs) :
    certifiedAll ds key ↔ ∀ js : List I, verify a.journal rows vs key js = some true := by
  rw [unrestricted105]
  simp only [verify_exact,projected ds key vs ok,passes_exact]
end Obligations.Audit.BookFill.Sales.Timed.OrderAudit
