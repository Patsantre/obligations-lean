import Audit.BookVersionsGlobal
namespace Obligations.Audit.BookFill.Versions
open Consistency Composition BookReadings BookChronology Identity Documents
open ParagraphFields BookPropagation
variable {P I : Type} [DecidableEq P] {r : Profile}

open Origin Events Sales.Timed Paragraphs BookSuretyPayment
variable (s : Source P r)
variable (src : I → Source P r)

abbrev Copy := Σ i, Revision (books src i)
def original (x : Copy src) := src x.1
def correction (x : Copy src) : Revision (books (original src) x) := x.2
def unchanged (i : I) : Copy src :=
  let d := books src i
  ⟨i,d.out,d.amount,rfl,rfl,rfl,d.now⟩

local notation "S" => original src
local notation "Rev" => Sales.Timed.revised (books (original src)) (correction src)

def combined := family Rev (ties S)

theorem simultaneous_revisions :
    JointlyRealizable (combined src) ↔ penalties src ∧ sameParts src := by
  rw [combined,revisions105]
  constructor
  · rintro ⟨court,part⟩
    exact ⟨fun i j => court (unchanged src i) (unchanged src j),
      fun i j => part (unchanged src i) (unchanged src j)⟩
  rintro ⟨court,part⟩
  exact ⟨fun i j => court i.1 j.1,fun i j => part i.1 j.1⟩

theorem all_replies :
    JointlyRealizable (combined src) ↔
      ∃ (reg : Register P) (h : ∀ i, reflects (src i) reg),
        resolved S (correction src) reg (fun i => h i.1) := by
  rw [simultaneous_revisions,← sources105,register_exact]
  constructor
  · rintro ⟨reg,h⟩
    exact ⟨reg,h,resolve reg S (correction src) (fun i => h i.1)⟩
  rintro ⟨reg,h,_⟩
  exact ⟨reg,h⟩

end Obligations.Audit.BookFill.Versions
