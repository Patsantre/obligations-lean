import Audit.BookIntakeReject
namespace Obligations.Audit.BookFill.Intake
open Consistency Composition Paragraphs ParagraphSources RegistryIdentity BookReadings BookChronology
open BookSuretyPayment
open Surety (Moment ConsecutivePayments PostedPayments)
variable {Id Party : Type} [DecidableEq Id] [DecidableEq Party]


open Origin Versions
variable {Bank I : Type} [DecidableEq Bank] (zs : I → Packet Party Bank)
  (held : I → Bool) (ids : List I) (r : Profile)

def checkReading :=
  ids.all (fun i => decide ((zs i).q.reading = r)) && (screen zs held ids).isNone

theorem required_reading (ok : complete zs held r) (i : I) : (zs i).q.reading = r := by
  obtain ⟨src,data,_⟩ := ok
  rw [← (data i).choose_spec.court]
  exact (src i).reading

theorem required_check (cover : ∀ i, i ∈ ids) (ok : complete zs held r) :
    checkReading zs held ids r = true := by
  have read := required_reading zs held r ok
  obtain ⟨src,data,law⟩ := ok
  have clean : screen zs held ids = none := by
    apply (screen_exact zs held ids cover).mpr
    refine ⟨?_,(from_rows zs held ids r cover src data).mpr law⟩
    intro i
    obtain ⟨v,m⟩ := data i
    have b := source_bounds (src i)
    rw [m.bank,m.observed] at b
    exact (passes_exact _).mpr ⟨v,m.input,b⟩
  simp [checkReading,clean,List.all_eq_true,read]

theorem checkReading_exact (cover : ∀ i, i ∈ ids) (counter : ∀ i, TillLink (zs i).till (zs i).q) :
    checkReading zs held ids r = true ↔ complete zs held r := by
  refine ⟨?_,required_check zs held ids r cover⟩
  simp only [checkReading,Bool.and_eq_true,List.all_eq_true,decide_eq_true_iff]
  rintro ⟨same,clean⟩
  apply (complete_iff zs held ids r cover (fun i => ⟨counter i⟩) (fun i => same i (cover i))).mp
  cases h : screen zs held ids <;> simp [h] at clean ⊢

theorem primary (cover : ∀ i, i ∈ ids) (counter : ∀ i, TillLink (zs i).till (zs i).q) :
    checkReading zs held ids sarbash = true ↔ complete zs held sarbash :=
  checkReading_exact zs held ids sarbash cover counter

theorem unique_reading (i : I) {other : Profile} (x : complete zs held r)
    (y : complete zs held other) : r = other :=
  (required_reading zs held r x i).symm.trans (required_reading zs held other y i)

end Obligations.Audit.BookFill.Intake
