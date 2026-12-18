import Audit.BookIncomingCutsClock
namespace Obligations.Audit.BookIncomingCuts
open DebtAssumption BookPaperCuts BookRiskCuts
open BookAssetCuts (last)
open BookPriceCuts (debt)
open BookAssentCuts (Item)
open Surety (Moment)
set_option maxHeartbeats 1200000
set_option maxRecDepth 8192
set_option quotPrecheck false

open ClaimTransfer.Formality (Medium FileFacts)
def record (m : Medium) : FileFacts Nat Nat :=
  {source := 101,originalForm := some .written,agreed := tick 10,
   completeThrough := last,formSettledOn := some ⟨50,0⟩,writingRule := .expressInvalidity,
   instruments := [⟨⟨101,94,1,7,some [101]⟩,tick 10,⟨50,0⟩,m⟩]}

def documented (e p prior : Bool) (m : Medium) : File Nat Nat Item :=
  {file e p prior with facts := {assent prior with form := some ⟨ref,record m,fun _ => some [1,7]⟩}}

variable (e p prior : Bool)
theorem forms :
    read (documented e p prior (.paper true)) last = read (file e p prior) last ∧
    read (documented e p prior .oral) last =
      .ok (debt e p,.form .invalid,.originalOnly,none) := by
  rw [(cuts e p prior).2.2.2]
  cases e <;> cases p <;> cases prior <;> constructor <;> rfl

def mode (c : Clause) :=
  let a := {agreement with signers := Signers.creditorAndIncoming,business := ⟨true,true,true⟩,clause := c,notBefore := none}
  let f := {file false false false with agreement := a,facts := BookIncoming.direct a (tick 10) last none}
  (f.atTime last last).map fun x => (x.2.finding,x.2.mode)

theorem modes :
    mode .ordinary = .ok (.transferred,.solidary) ∧
    mode .release = .ok (.transferred,.replacement) ∧
    mode .subsidiary = .ok (.transferred,.subsidiary) := by
  have eq : ∀ c, mode c = BookIncoming.business c := by intro c; cases c <;> rfl
  rw [eq,eq,eq]
  exact BookIncoming.modes

end Obligations.Audit.BookIncomingCuts
