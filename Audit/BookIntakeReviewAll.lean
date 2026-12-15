import Audit.BookIntakeReview
namespace Obligations.Audit.BookFill.Intake
open Consistency Composition Paragraphs ParagraphSources RegistryIdentity BookReadings BookChronology
open BookSuretyPayment
open Surety (Moment ConsecutivePayments PostedPayments)
variable {Id Party : Type} [DecidableEq Id] [DecidableEq Party]


variable {Bank I : Type} [DecidableEq Bank] (zs : I → Documents Party Bank)
  (held : I → Bool) (r : Profile)

variable (ids : List I)
def reviewAll := ids.all fun i => ids.all fun j => openTwo zs held r i j

theorem review_required (ok : unified zs held r) : reviewAll zs held r ids = true := by
  simp only [reviewAll,List.all_eq_true]
  exact fun i _ j _ => necessary zs held r ok i j

theorem reviewAll_exact (cover : ∀ i, i ∈ ids) (counter : ∀ i, TillLink (zs i).till (zs i).q) :
    reviewAll zs held r ids = true ↔ unified zs held r := by
  refine ⟨?_,review_required zs held r ids⟩
  simp only [reviewAll,List.all_eq_true]
  intro good
  exact (unified_exact zs held r counter).mpr fun i j => good i (cover i) j (cover j)

theorem review105 (cover : ∀ i, i ∈ ids) (counter : ∀ i, TillLink (zs i).till (zs i).q) :
    reviewAll zs held sarbash ids = true ↔ unified zs held sarbash :=
  reviewAll_exact zs held sarbash ids cover counter

theorem no_bank (i : I) (bad : (zs i).bank.check = false) : ¬unified zs held r := by
  rintro ⟨ps,same,_⟩
  rw [← same i] at bad
  let b := (ps i).bank
  have good : (unpack b).verified := ⟨b.checked,b.bound,b.verified⟩
  exact Bool.noConfusion (bad.symm.trans ((unpack b).check_exact.mpr good))

theorem strip_iff (ps : I → Packet Party Bank) :
    unified (strip ∘ ps) held r ↔ complete ps held r := by
  constructor
  · rintro ⟨qs,same,good⟩
    have eq : qs = ps := funext fun i => decode_unique _ _ (same i) rfl
    exact eq ▸ good
  exact fun h => ⟨ps,fun _ => rfl,h⟩

end Obligations.Audit.BookFill.Intake
