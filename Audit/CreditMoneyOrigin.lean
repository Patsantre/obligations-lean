import Audit.CreditMoneyTransitions

namespace Obligations.Audit.CreditMoneyOrigin
open BatchCounterCarry BatchCounterSeries BatchCounterBands BatchCounterArchive
open BatchCounterTotals BatchCounterOrder BatchSetoffTrace Consistency
open BatchSetoffSeries (File Case)
open Setoff Surety
variable {P Q R : Type} [DecidableEq P]

theorem copyOf (k : BatchPayments.Debt P) (t : Moment) (id : String) (rs : Records P)
    (ms : List Match) (cp : Copies k t id rs ms) (m : Match) (mem : m ∈ ms) :
    m.declaration = id ∧ m.decision = t ∧ t.before m.effective = false ∧ 0 < m.units ∧
    ∃ key, BatchCounterCarry.row k t id key m ∈ rs := by
  induction cp with
  | nil => contradiction
  | cons _ a key tag time decision positive ih =>
    rcases List.mem_cons.mp mem with rfl|e
    · exact ⟨tag,decision,time,positive,key,.head _⟩
    obtain ⟨h,d,u,p,j,q⟩ := ih e
    exact ⟨h,d,u,p,j,.tail _ q⟩

variable (f : File P Q R) (dir : Directory P) (a : Case P)

def origin (hs : List (Instruction P)) (rs : Records P) (v : Posting P) (m : Match) :=
  ∃ h ∈ hs, ∃ past used z, good f dir a past used h ∧ v = posting h z ∧
    Composition.Witness (AssignedBar.model P Unit) (facts f dir past used h) z ∧
    m ∈ z.ledger.entries ∧ m.declaration = h.filing.id ∧ m.decision = ⟨h.filing.day,0⟩ ∧
    m.decision.before m.effective = false ∧ 0 < m.units ∧
    SetoffPostingConsistency.UnitsExcluded z.ledger m ∧
    ∃ key, BatchCounterCarry.row h.counter m.decision m.declaration key m ∈ rs

theorem retained (past : Records P) (used : Nat) (hs : List (Instruction P))
    (rs : Records P) (done : collect f dir past used hs = some rs) :
    ∀ r ∈ past, r ∈ rs := by
  induction hs generalizing past used with
  | nil =>
    rw [collect] at done
    cases done
    exact fun _ h => h
  | cons h hs ih =>
    rw [collect] at done
    split at done
    · intro r mem
      exact ih _ _ done r ((ChoiceLossBook.mem_append ..).mpr (.inr mem))
    contradiction

theorem locate (past : Records P) (used : Nat) (hs : List (Instruction P))
    (vs : List (Posting P)) (rs : Records P) (run : follows f dir a past used hs vs)
    (done : collect f dir past used hs = some rs) (v : Posting P) (mv : v ∈ vs)
    (m : Match) (mm : m ∈ v.row.entries) : origin f dir a hs rs v m := by
  induction hs generalizing past used vs with
  | nil => cases vs <;> contradiction
  | cons h hs ih =>
    cases vs with
    | nil => contradiction
    | cons w ws =>
      obtain ⟨ok,z,produced,rfl,tail⟩ := run
      rw [collect,show assess f dir past used h = .ok (some z) from produced] at done
      rcases List.mem_cons.mp mv with rfl|later
      · have member : m ∈ z.ledger.entries := mm
        have rev : m ∈ z.ledger.entries.reverse :=
          MoveDates.reverseMember (by rw [List.reverse_reverse]; exact member)
        obtain ⟨tag,date,time,pos,key,mem⟩ := copyOf _ _ _ _ _
          (BatchCounterWindow.copy f dir a _ _ _ _ ok produced) m rev
        have delivery : AssignedBar.delivered (facts f dir past used h) := by
          obtain ⟨_,_,_,_,_,_,_,_,_,_,domain⟩ := ok.2.2.2.2
          exact domain.1
        refine ⟨h,.head _,past,used,z,ok,rfl,(AssignedBar.witness _ _ delivery).mpr produced,
          member,tag,date,by rw [date]; exact time,pos,
          AssignedBar.noReuse _ _ produced m member,key,?_⟩
        rw [date,tag]
        exact retained f dir (carry h z ++ past) (used + (posting h z).row.amount) hs rs done _
          ((ChoiceLossBook.mem_append ..).mpr (.inl mem))
      obtain ⟨j,mj,proof⟩ := ih _ _ _ tail done later
      exact ⟨j,.tail _ mj,proof⟩

end Obligations.Audit.CreditMoneyOrigin
