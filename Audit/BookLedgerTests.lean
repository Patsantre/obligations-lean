import Audit.BookLedgerOptions
namespace Obligations.Audit.BookLedger
open BookFill Consistency Composition Paragraphs ParagraphSources RegistryIdentity BookReadings BookChronology BookSuretyPayment
set_option maxRecDepth 8192
set_option maxHeartbeats 3000000
open BookSemantic BookBeneficiary BookUnified BookFill.ChargeTests

theorem example_range :
    options .author 0 [firstRecord] [] = [25,24,23,22,21,20,19,18,17,16,15] := by decide

theorem entry_fixes :
    options .author 0 [firstRecord] [⟨420,30⟩] = [20] ∧
    options .hypotheticalOrder 9 [firstRecord] [⟨420,30⟩] = [20] := by decide

theorem bad_mix :
    options .author 9 [firstRecord] [] = [] ∧
    options .hypotheticalOrder 0 [firstRecord] [] = [] ∧
    options .author 0 [firstRecord] [⟨420,30⟩,⟨420,31⟩] = [] := by decide

theorem no_gap (r : BookCoercion.Reading) :
    let a := sample r [firstRecord,⟨420,30⟩]
    ∃ o, result a 20 o ∧ ∀ d u, result a d u → u = o := by
  let a := sample r [firstRecord,⟨420,30⟩]
  have ha : model.admissible a := ⟨rfl,rfl,(chronology _ [firstRecord,⟨420,30⟩]).mp (by decide)⟩
  have eq : solutions a.history.rows = [20] := by
    change solutions [firstRecord,⟨420,30⟩] = [20]
    decide
  obtain ⟨o,h⟩ := (list_exact a ha 20).mp (by rw [eq]; simp)
  refine ⟨o,h,?_⟩
  intro d u g
  apply (same_iff a d 20 u o g h).mpr
  have m := (list_exact a ha d).mpr ⟨u,g⟩
  simpa [eq] using m

end Obligations.Audit.BookLedger
