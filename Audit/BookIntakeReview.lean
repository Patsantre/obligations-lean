import Audit.BookIntakeDecode
namespace Obligations.Audit.BookFill.Intake
open Consistency Composition Paragraphs ParagraphSources RegistryIdentity BookReadings BookChronology
open BookSuretyPayment
open Surety (Moment ConsecutivePayments PostedPayments)
variable {Id Party : Type} [DecidableEq Id] [DecidableEq Party]


variable {Bank I : Type} [DecidableEq Bank] (zs : I → Documents Party Bank)
  (held : I → Bool) (r : Profile)

def unified :=
  ∃ ps : I → Packet Party Bank, (∀ i, strip (ps i) = zs i) ∧ complete ps held r

def openTwo (i j : I) :=
  match decode (zs i),decode (zs j) with
  | some p,some q =>
    checkReading (fun b : Bool => if b then q else p)
      (fun b : Bool => if b then held j else held i) [false,true] r
  | _,_ => false

theorem two_packets (ps : I → Packet Party Bank) (same : ∀ i, strip (ps i) = zs i) (i j : I) :
    openTwo zs held r i j = checkTwo ps held r i j := by
  rw [openTwo,(decode_exact _ _).mpr (same i),(decode_exact _ _).mpr (same j)]
  simp only [checkTwo,Function.comp_def,Versions.Catalog.couple]
  congr 1 <;> funext b <;> cases b <;> rfl

theorem necessary (ok : unified zs held r) (i j : I) : openTwo zs held r i j = true := by
  obtain ⟨ps,same,h⟩ := ok
  rw [two_packets _ _ _ _ same]
  exact pair_required _ _ _ h i j

theorem unified_exact (counter : ∀ i, TillLink (zs i).till (zs i).q) :
    unified zs held r ↔ ∀ i j, openTwo zs held r i j = true := by
  refine ⟨necessary zs held r,?_⟩
  intro valid
  have found (i : I) : ∃ p, strip p = zs i := by
    have test := valid i i
    cases h : decode (zs i) with
    | none => simp [openTwo,h] at test
    | some p => exact ⟨p,(decode_exact _ _).mp h⟩
  let ps := fun i => (found i).choose
  have same (i) : strip (ps i) = zs i := (found i).choose_spec
  have till (i) : TillLink (ps i).till (ps i).q := by
    have link := counter i
    rw [← same i] at link
    exact link
  refine ⟨ps,same,(all_cases ps held r till).mpr ?_⟩
  intro i j
  rw [← two_packets zs held r ps same]
  exact valid i j

end Obligations.Audit.BookFill.Intake
