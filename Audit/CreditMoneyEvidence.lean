import Audit.CreditMoneyPosting

namespace Obligations.Audit.CreditMoneyEvidence
open CreditMoneyPosting CreditMoneyOrigin CreditMoneyVersions CreditMoneyChanges
open BatchCounterSeries BatchCounterBands BatchCounterTotals BatchCounterCarry
open BatchSetoffSeries (File Case)
open Setoff Surety Discharge JournalDelta

variable {P Q R I : Type} [DecidableEq P] {keys : I → Target String P}
variable (f : File P Q R) (dir : Directory P) (a : Case P)
  (hs : List (Instruction P)) (vs : List (Posting P))

def supported (x : Version keys) :=
  x.frame.time = ⟨x.frame.time.day,0⟩ ∧
  x.frame.posts = through x.frame.time.day vs ∧
  certified f dir a hs vs x.book x.frame.time.day

def onUnit (k : Target String P) (u : Nat) (v : Posting P) (m : Match) :=
  v.target = k ∧ m ∈ v.row.entries ∧ m.activePart.has u = true

theorem included (x : Version keys) (ok : supported f dir a hs vs x)
    (i : I) (v : Posting P) (mv : v ∈ through x.frame.time.day vs)
    (target : v.target = keys i) (m : Match) (mm : m ∈ v.row.entries) :
    m.activePart ∈ (prior x i).ended ∧ m.activePart ∈ (after x i).ended := by
  obtain ⟨time,_,source⟩ := ok
  obtain ⟨j,_,_,_,z,_,e,_,_,tag,date,le,_,_,key,mr⟩ := source v mv m mm
  have whenSeen : m.decision.day ≤ x.frame.time.day := by
    rw [date]
    have h := (BatchCounterPrefix.front vs x.frame.time.day).choose_spec.2 v mv
    rw [e] at h
    exact h
  have same : j.counter = keys i := by rw [e] at target; exact target
  let r := x.frame.rows i
  have eq : r.key = keys i := x.frame.same i
  have check := r.checked
  rw [CreditOperationReview.review] at check
  obtain ⟨d,found,_⟩ := (LedgerInsert.seq ..).mp check
  have posted : JournalRecords.posted r.key x.frame.time x.frame.time m.declaration
      m.activePart (BatchCounterCarry.row j.counter m.decision m.declaration key m) = true := by
    rw [eq,← same,time]
    rw [date] at whenSeen le ⊢
    simp [JournalRecords.posted,BatchCounterCarry.row,ClaimTransfer.Statutory.Evidence.atTime,
      Moment.before] at whenSeen le ⊢
    <;> omega
  have rest := BatchCounterCredit.otherEnd x.book r.key d x.frame.time r.history found r.hist
    _ mr _ _ posted
  exact ⟨rest,(PaymentCreditParts.partitioned r.history x.frame.time x.frame.time _).mpr (.inl rest)⟩

def counted (x y : Version keys) (i : I) (u : Nat) :=
  (free (after x i) u && !free (prior y i) u) && decide (u < (prior y i).face) &&
    hit (slices (keys i) y.frame.posts) u

theorem tally_eq (x y : Version keys) (i : I) :
    (change x y i).offset = tally (max (after x i).face (prior y i).face) (counted x y i) := rfl

theorem exact (valid : acceptable f vs) (x y : Version keys)
    (old : supported f dir a hs vs x) (new : supported f dir a hs vs y)
    (i : I) (u : Nat) :
    counted x y i u = true ↔ free (after x i) u = true ∧ u < (prior y i).face ∧
      ∃ v ∈ vs, x.frame.time.day < v.row.day ∧ v.row.day ≤ y.frame.time.day ∧
        ∃ m, onUnit (keys i) u v m ∧ origin f dir a hs y.book.records v m := by
  have seen := fun day v => visible _ _ _ _ day vs valid.1 v
  simp only [counted,Bool.and_eq_true,Bool.not_eq_true,decide_eq_true_eq,new.2.1]
  constructor
  · rintro ⟨⟨⟨openX,_⟩,lt⟩,hitY⟩
    obtain ⟨p,mem,here⟩ := List.any_eq_true.mp hitY
    obtain ⟨v,mv,key,m,mm,rfl⟩ := (member _ _ _).mp mem
    obtain ⟨inside,le⟩ := (seen _ _).mp mv
    refine ⟨openX,lt,v,inside,?_,le,m,⟨key,mm,here⟩,new.2.2 _ mv _ mm⟩
    apply Nat.lt_of_not_ge
    intro early
    have oldMem := (seen _ _).mpr ⟨inside,early⟩
    have closed := (included f dir a hs vs x old i v oldMem key m mm).2
    have yes : hit (after x i).ended u = true := List.any_eq_true.mpr ⟨_,closed,here⟩
    simp [free,yes] at openX
  rintro ⟨openX,lt,v,inside,_,le,m,⟨key,mm,here⟩,_⟩
  have mv := (seen _ _).mpr ⟨inside,le⟩
  have closed := (included f dir a hs vs y new i v mv key m mm).1
  have yes : hit (prior y i).ended u = true := List.any_eq_true.mpr ⟨_,closed,here⟩
  exact ⟨⟨⟨openX,by simp [free,yes]⟩,lt⟩,
    List.any_eq_true.mpr ⟨_,(member _ _ _).mpr ⟨v,mv,key,m,mm,rfl⟩,here⟩⟩

end Obligations.Audit.CreditMoneyEvidence
