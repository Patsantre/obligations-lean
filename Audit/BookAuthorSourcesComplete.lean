import Audit.BookAuthorSourcesJoint
namespace Obligations.Audit.BookAuthorSources
open BookSharedSources BookDiagnosis.Positive BookSourceOrders BookFill BookFill.ChargeTests
open PersonalLiquidationConsistency (Sequence)
set_option maxHeartbeats 9000000
set_option maxRecDepth 8192
variable (part objected intact yes : Bool) (seq : Sequence)
set_option quotPrecheck false
local notation "Sheets" => archive .author .registered part objected intact yes seq (some 16) (some 15) 0

theorem empty105 (m : Mode) (court : Nat) :
    supported ([] : List FileRow) m
      (archive .author .registered part objected intact yes seq (some 16) (some 15) court) ↔
      court = 0 := by
  rw [← exact105,testCourt,Bool.and_eq_true,beq_iff_eq,beq_iff_eq]
  exact ⟨And.right,fun h => ⟨by cases m <;> decide,h⟩⟩

theorem contrast105 (m : Mode) :
    supported ([] : List FileRow) m Sheets ∧
    ¬ supported ([] : List FileRow) m
      (archive .author .registered part objected intact yes seq (some 16) (some 15) 9) ∧
    supported ([] : List FileRow) m
      (archive .hypotheticalOrder .registered part objected intact yes seq (some 16) (some 15) 9) := by
  rw [empty105,empty105,← exact105]
  cases m <;> decide

theorem repeated105 :
    supported (repeatAt 0) .after Sheets ∧ ¬ supported (repeatAt 0) .before Sheets ∧
    ¬ supported (repeatAt 1) .after Sheets := by
  simp only [author105]
  decide

theorem restored105 :
    ¬ supported [unknown] .before Sheets ∧
    supported [unknown,evidence .applicable] .before Sheets ∧
    supported [unknown,evidence .absent] .before Sheets ∧
    supported [unknown,evidence .excluded] .before Sheets := by
  simp only [author105]
  decide

theorem impossible105 (m : Mode) :
    ¬ (∃ f, valid [evidence .absent,evidence .applicable] f) ∧
    ¬ supported [evidence .absent,evidence .applicable] m Sheets := by
  have no : ¬ (∃ f, valid [evidence .absent,evidence .applicable] f) := by
    rw [← backgroundExact]; decide
  exact ⟨no,fun h => no h.1⟩


theorem incompatible105 :
    supported [entry opposite 0 true] .after Sheets ∧
    ¬ supported [unknown,entry opposite 0 true] .after Sheets := by
  simp only [author105]
  decide

/-- У каждого результата есть обоснование приоритета в своём уточнении фактов. -/
inductive authorized {Y : Type} : Requests Y → Resolved Y → Prop where
  | nil : authorized [] []
  | cons {y : Y} {q : Question} {z : BookPriority.Result}
      {xs : Requests Y} {ys : Resolved Y}
      (reason : ∃ f, justified q f z) (rest : authorized xs ys) :
      authorized ((y,q)::xs) ((y,q,z)::ys)

theorem authorityBranches {Y : Type} (ls : Requests Y) (us : Resolved Y) :
    authorized ls us ↔ BookSourceOrders.faithful ls us := by
  constructor
  · intro h
    induction h with
    | nil => exact .nil
    | cons reason _ ih =>
      obtain ⟨f,h⟩ := reason
      obtain ⟨c,e⟩ := (applies ..).mp h
      exact .cons ⟨f,c,e.symm⟩ ih
  intro h
  induction h with
  | nil => exact .nil
  | cons b _ ih =>
    obtain ⟨f,c,e⟩ := b
    exact .cons ⟨f,(applies ..).mpr ⟨c,e.symm⟩⟩ ih

theorem independent105 (mode : BookCoercion.Reading) (v : Variant) (x : Option Nat)
    (gap : Option Int) (ls : Requests (BookChronology.Lawsuits String String)) :
    each x gap ls v = true ↔ ∀ us, authorized ls us → ∃ read,
      archive mode v part objected intact yes seq x gap (BookAuthorArchive.fee mode) read ∧
      respects us read := by
  simp only [authorityBranches]
  exact BookAuthorSources.each105 mode v part objected intact yes seq x gap ls

end Obligations.Audit.BookAuthorSources
