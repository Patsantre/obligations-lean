import Audit.BatchCounterPrefix
namespace Obligations.Audit.BatchCounterWindow
open BatchCounterSeries BatchCounterBands BatchCounterOrder BatchCounterCarry BatchCounterArchive
open BatchCounterTotals BatchSetoffTrace
open BatchSetoffSeries (File Case)
open Setoff Surety
variable {P Q R : Type} [DecidableEq P]
variable (day : Nat)

def pending (rs : Records P) :=
  ∀ x ∈ rs, ∃ id, x.ground = .setoff id ∧ x.happened.atTime ⟨day,0⟩ = none

theorem pendingCopies (k : BatchPayments.Debt P) (d : Nat) (id : String)
    (rs : Records P) (ms : List Match) (cp : Copies k ⟨d,0⟩ id rs ms)
    (lt : day < d) : pending day rs := by
  induction cp with
  | nil => simp [pending]
  | cons _ m key _ _ _ _ ih =>
    intro x h
    rcases List.mem_cons.mp h with rfl|prior
    · exact ⟨id,rfl,by simp [row,ClaimTransfer.Statutory.Evidence.atTime,Moment.before,lt]⟩
    exact ih x prior

variable (f : File P Q R) (dir : Directory P) (a : Case P)

theorem copy (past : Records P) (used : Nat) (h : Instruction P) (z : AssignedSetoff.Result P)
    (ok : good f dir a past used h) (run : AssignedBar.produced (facts f dir past used h) z) :
    Copies h.counter ⟨h.filing.day,0⟩ h.filing.id (carry h z) z.ledger.entries.reverse := by
  have date : AssignedBar.delivered (facts f dir past used h) := by
    obtain ⟨_,_,_,_,_,_,_,_,_,_,domain⟩ := ok.2.2.2.2
    exact domain.1
  have cp := assigned _ z date run
  change Copies (dir.claim h.counter).target ⟨h.filing.day,0⟩ h.filing.id
    (z.ledger.book.records.filter (volume (dir.claim h.counter).target h.filing.id))
    z.ledger.entries.reverse at cp
  rw [ok.1] at cp
  exact cp

theorem future (past : Records P) (used : Nat) (hs : List (Instruction P))
    (vs : List (Posting P)) (t : follows f dir a past used hs vs)
    (lt : ∀ v ∈ vs, day < v.row.day) :
    ∃ rs, collect f dir past used hs = some (rs ++ past) ∧ pending day rs := by
  induction hs generalizing past used vs with
  | nil =>
    cases vs with
    | nil => exact ⟨[],rfl,by simp [pending]⟩
    | cons => contradiction
  | cons h hs ih =>
    cases vs with
    | nil => contradiction
    | cons v vs =>
      obtain ⟨good,z,run,rfl,rest⟩ := t
      obtain ⟨rs,done,dates⟩ := ih _ _ _ rest (fun v m => lt v (.tail _ m))
      have cp := copy f dir a _ _ _ _ good run
      refine ⟨rs ++ carry h z,?_,?_⟩
      · change assess f dir past used h = .ok (some z) at run
        rw [collect,run,List.append_assoc]
        exact done
      intro r mem
      rcases (ChoiceLossBook.mem_append ..).mp mem with m|m
      · exact dates r m
      exact pendingCopies day _ _ _ _ _ cp (lt _ (.head _)) r m

theorem splitAtDay (past : Records P) (since used : Nat) (hs : List (Instruction P))
    (vs : List (Posting P)) (t : follows f dir a past used hs vs)
    (ord : checked (BatchSetoffSeries.paymentsTo f) (BatchSetoffSeries.face f)
      (BatchSetoffSeries.face f) since used (blocks used vs)) :
    ∃ early late, collect f dir past used hs = some (late ++ (early ++ past)) ∧
      pending day late ∧ dated day early ∧
      ∀ k, parts k early = ((slices k (through day vs)).map Discharge.Extent.part).reverse := by
  induction hs generalizing past since used vs with
  | nil =>
    cases vs with
    | nil => exact ⟨[],[],rfl,by simp [pending],by simp [dated],fun _ => rfl⟩
    | cons => contradiction
  | cons h hs ih =>
    cases vs with
    | nil => contradiction
    | cons v vs =>
      rw [blocks,checked] at ord
      have tail := ord.2.2.2
      simp only [Block.amount,counted] at tail
      rw [through]
      split
      · rename_i le
        obtain ⟨good,z,run,rfl,rest⟩ := t
        obtain ⟨early,late,done,pen,dates,ps⟩ := ih _ _ _ _ rest tail
        have cp := copy f dir a _ _ _ _ good run
        refine ⟨early ++ carry h z,late,?_,pen,?_,?_⟩
        · change assess f dir past used h = .ok (some z) at run
          rw [collect,run,List.append_assoc early]
          exact done
        · intro r mem
          rcases (ChoiceLossBook.mem_append ..).mp mem with m|m
          · exact dates r m
          exact copyDates _ day _ _ _ _ cp le r m
        · intro k
          rw [BatchCounterArchive.split,ps,copyParts _ _ _ _ _ _ cp,slices]
          by_cases same : h.counter = k <;>
            simp [posting,BatchSetoffSeries.block,same,flipMap,List.reverse_append]
      · rename_i no
        have lt : day < v.row.day := Nat.lt_of_not_ge no
        obtain ⟨late,done,pen⟩ := future day f dir a _ _ _ _ t (by
          intro w mem
          rcases List.mem_cons.mp mem with rfl|m
          · exact lt
          have ge := BatchCounterPrefix.later _ _ _ _ _ tail w m
          exact Nat.lt_of_lt_of_le lt (Nat.le_trans (Nat.le_succ _) ge))
        exact ⟨[],late,done,pen,by simp [dated],fun _ => rfl⟩

end Obligations.Audit.BatchCounterWindow
