import Audit.BookSharedRangeWitness
import Audit.BookRevisionHistory
namespace Obligations.Audit.BookRevoke
open IndependentGuarantee IndependentGuarantee.Variation
open Surety (Moment)
set_option maxHeartbeats 3000000
set_option maxRecDepth 8192

/- С. 179–180. Используем тот же журнал, что для изменения суммы,
но отдельное полномочие на полный отзыв. Условные варианты формы
и числовые метки времени остаются реконструкцией. -/
inductive Form where
  | original | written | oral | channel
  deriving DecidableEq

def term : Form → Option (VariationForm String)
  | .original => none
  | .written => some .written
  | .oral => some .oral
  | .channel => some (.specified .electronic "registry")

def valid (f : Form) (m : Medium) : Bool :=
  match f with
  | .original | .written => m != .oral
  | .oral => m == .oral
  | .channel => false

def file (f : Form) (m : Medium) (assent : Bool) :=
  BookRevision.dossier [{scope := .revoke,form := term f,withAssent := assent}] .revoke m false

def first (f : Form) (m : Medium) (assent : Bool) :=
  ((file f m assent).stateAt ⟨13,2⟩).map fun s => s.decisions.head?.map Prod.snd

theorem form (f : Form) (m : Medium) (assent : Bool) :
    first f m assent = .ok (some (if !valid f m then .wrongForm
      else if assent then .awaitingBeneficiary else .accepted)) := by
  cases f <;> cases m <;> cases assent <;> rfl

theorem missing (m : Medium) :
    ((BookRevision.dossier [] .revoke m false).stateAt ⟨13,2⟩).map
      (fun s => s.decisions.head?.map Prod.snd) = .ok (some .noPower) := by
  cases m <;> rfl

end Obligations.Audit.BookRevoke
