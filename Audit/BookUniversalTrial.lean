import Audit.BookUniversalLaw
namespace Obligations.Audit.BookFill.Universal
open Consistency Composition BookReadings BookChronology Identity Events Origin Documents
open Paragraphs BookSuretyPayment Sales.Timed
variable {P I : Type} [DecidableEq P] {r : Profile}
variable {a : Archive P} (f : Policy P)

noncomputable def resolved (t : Trial a r) : Source P r :=
  t.compile _ (selection _ t.valid (f (courtId t.q))).1

theorem recorded_source (t : Trial a r) : FromArchive a (resolved f t) :=
  t.origin _ (selection _ t.valid (f (courtId t.q))).1

noncomputable def before (t : Trial a r) : File a r :=
  let s := resolved f t
  ⟨s,recorded_source f t,⟨s.book.out,s.book.amount,rfl,rfl,rfl,s.book.now⟩⟩

variable (ts : I → Trial a r)
local notation "B" => fun i => before f (ts i)
local notation "C" => collection B
local notation "H" => historiesFrom C
local notation "M" => simultaneous105 C (links C) H (ties (sources B))

theorem penalties_agree : missingAgreement (applyPolicy ts f) := by
  intro i j key _
  have id : courtKey (applyPolicy ts f i) = courtKey (applyPolicy ts f j) := key.1
  have read (k) : FromArchive a (applyPolicy ts f k) := recorded_source f (ts k)
  rw [selected ts f i,selected ts f j,id,same_court a _ read i j id]

theorem trial_witness (u : Assessment (Point H → Lawsuits String P) Profile)
    (ok : (M).admissible u) : Witness M u (restrict B H) :=
  uniform_witness B (oldFacts B) (penalties_agree f ts) u ok

variable {rows : List (Sales.Notice String)}
noncomputable def after (s : Issue a rows sarbash) : File a sarbash :=
  ⟨resolved f s.trial,recorded_source f s.trial,change (certified (fun _ : Unit => s) f ())⟩

variable (ds : I → Issue a rows sarbash)
local notation "Y" => fun i => after f (ds i)
local notation "Z" => collection Y
local notation "G" => historiesFrom Z
local notation "N" => simultaneous105 Z (links Z) G (ties (sources Y))

theorem certified_facts : consistentFacts Z (fun _ => []) := by
  have read (i) : recorded a.journal (originals (certified ds f) i) :=
    (recorded_source f (ds i).trial).payment
  exact same_files (certified ds f) (common_journal _ a.journal read (fun _ _ _ => Eq.refl rows))

theorem notice_witness (u : Assessment (Point G → Lawsuits String P) Profile)
    (ok : (N).admissible u) : Witness N u (restrict Y G) :=
  uniform_witness Y (certified_facts f ds) (penalties_agree f (submissions ds)) u ok

end Obligations.Audit.BookFill.Universal
