import Audit.BookSharedSourcesSheet
namespace Obligations.Audit.BookSharedSources
open BookPriority BookSourceOrders
set_option maxRecDepth 4096
set_option maxHeartbeats 3000000

open BookFill BookFill.ChargeTests BookChronology
open PersonalLiquidationConsistency (Sequence)
open BookDiagnosis.Positive (Variant termsOf)

abbrev FileRow := Row (Lawsuits String String) Nat

def key (k : Nat) : Level → Nat
  | .named => k
  | .obligations => 8
  | _ => 9

def entry (q : Question) (k : Nat) (laterEvent : Bool) : FileRow :=
  ⟨if laterEvent then [suit,extra] else [suit],q,key k⟩

def repeatAt (k : Nat) := [entry unresolved 0 false,entry unresolved k true]

def known (s : Status) : Question :=
  {unresolved with data := fun l => if l = .named then s else priority l}

def evidence (s : Status) := entry (known s) 0 true
def unknown := entry unresolved 0 false

variable (part objected intact yes : Bool) (seq : Sequence)
local notation "Sheets" => sheet (termsOf Variant.registered) part objected intact yes seq (some 16) (some 15)
set_option maxHeartbeats 9000000
set_option maxRecDepth 8192

theorem repeated105 :
    supported (repeatAt 0) .after Sheets ∧ ¬ supported (repeatAt 0) .before Sheets ∧
    ¬ supported (repeatAt 1) .after Sheets := by
  simp only [← executable105]
  decide

theorem restored105 :
    ¬ supported [unknown] .before Sheets ∧
    supported [unknown,evidence .applicable] .before Sheets ∧
    supported [unknown,evidence .absent] .before Sheets ∧
    supported [unknown,evidence .excluded] .before Sheets := by
  simp only [← executable105]
  decide

theorem impossible105 (m : Mode) :
    ¬ (∃ f, valid [evidence .absent,evidence .applicable] f) ∧
    ¬ supported [evidence .absent,evidence .applicable] m Sheets := by
  have no : ¬ (∃ f, valid [evidence .absent,evidence .applicable] f) := by
    rw [← backgroundExact]; decide
  exact ⟨no,fun h => no h.1⟩

def opposite : Question := quote 500 400 (some 450)

theorem incompatible105 :
    supported [entry opposite 0 true] .after Sheets ∧
    ¬ supported [unknown,entry opposite 0 true] .after Sheets := by
  simp only [← executable105]
  decide

end Obligations.Audit.BookSharedSources
