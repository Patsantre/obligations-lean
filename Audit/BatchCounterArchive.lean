import Audit.BatchCounterCarry

namespace Obligations.Audit.BatchCounterArchive
open BatchPayments BatchCounterSeries BatchCounterBands BatchCounterCarry
open BatchSetoffSeries (File Case)
open Setoff Surety
open Subsidiary (Portion)
variable {P Q R : Type} [DecidableEq P]

def parts (k : Debt P) (rs : Records P) :=
  (rs.filter (fun r => r.target == k)).map (fun r => r.extent)

theorem split (k : Debt P) (rs ts : Records P) :
    parts k (rs ++ ts) = parts k rs ++ parts k ts := by
  induction rs with
  | nil => rfl
  | cons r rs ih => cases h : (r.target == k) <;> simp [parts,List.filter,h] at ih ⊢ <;> exact ih

theorem copyParts (k j : Debt P) (seen : Moment) (id : String) (rs : Records P) (ms : List Match)
    (t : Copies j seen id rs ms) :
    parts k rs = if j = k then (ms.map Match.activePart).map Discharge.Extent.part else [] := by
  induction t with
  | nil => simp [parts]
  | cons _ m key _ _ _ _ ih =>
    by_cases h : j = k
    · simp [parts,row,List.filter,h] at ih ⊢
      exact ih
    · simp [parts,row,List.filter,h,(beq_eq_false_iff_ne ..).mpr h] at ih ⊢
      exact ih

def dated (day : Nat) (rs : Records P) :=
  ∀ r ∈ rs, ∃ id p, JournalRecords.posted r.target ⟨day,0⟩ ⟨day,0⟩ id p r = true

theorem copyDates (j : Debt P) (day d : Nat) (id : String) (rs : Records P) (ms : List Match)
    (t : Copies j ⟨d,0⟩ id rs ms) (le : d ≤ day) : dated day rs := by
  induction t with
  | nil => simp [dated]
  | cons _ m key _ time _ _ ih =>
    intro r mem
    rcases List.mem_cons.mp mem with rfl|old
    · refine ⟨id,m.activePart,?_⟩
      simp [JournalRecords.posted,row,ClaimTransfer.Statutory.Evidence.atTime,Moment.before] at time ⊢
      <;> omega
    exact ih r old

variable (f : File P Q R) (dir : Directory P)

noncomputable def collect : Records P → Nat → List (Instruction P) → Option (Records P)
  | past,_,[] => some past
  | past,used,h::hs => do
    let .ok (some z) := assess f dir past used h | none
    collect (carry h z ++ past) (used + (posting h z).row.amount) hs

theorem flipMap {A B : Type} (g : A → B) (xs : List A) : xs.reverse.map g = (xs.map g).reverse := by
  induction xs <;> simp_all [List.reverse_cons]

set_option maxHeartbeats 400000 in
theorem archive (a : Case P) (past : Records P) (used day : Nat) (hs : List (Instruction P))
    (vs : List (Posting P)) (t : follows f dir a past used hs vs)
    (le : ∀ v ∈ vs, v.row.day ≤ day) :
    ∃ rs, collect f dir past used hs = some (rs ++ past) ∧ dated day rs ∧
      ∀ k, parts k rs = ((slices k vs).map Discharge.Extent.part).reverse := by
  induction hs generalizing past used vs with
  | nil =>
    cases vs with
    | nil => exact ⟨[],rfl,by simp [dated],fun _ => rfl⟩
    | cons => contradiction
  | cons h hs ih =>
    cases vs with
    | nil => contradiction
    | cons v vs =>
      obtain ⟨good,z,run,eq,rest⟩ := t
      subst v
      obtain ⟨rs,done,dates,ps⟩ := ih _ _ _ rest (fun v m => le v (.tail _ m))
      have date : AssignedBar.delivered (facts f dir past used h) := by
        obtain ⟨_,_,_,_,_,_,_,_,_,_,domain⟩ := good.2.2.2.2
        exact domain.1
      have cp := assigned _ z date run
      change Copies (dir.claim h.counter).target ⟨h.filing.day,0⟩ h.filing.id
        (z.ledger.book.records.filter (volume (dir.claim h.counter).target h.filing.id))
        z.ledger.entries.reverse at cp
      rw [good.1] at cp
      refine ⟨rs ++ carry h z,?_,?_,?_⟩
      · change assess f dir past used h = .ok (some z) at run
        rw [collect,run,List.append_assoc]
        exact done
      · intro r mem
        rcases (ChoiceLossBook.mem_append ..).mp mem with m|m
        · exact dates r m
        exact copyDates _ day _ _ _ _ cp (le _ (.head _)) r m
      · intro k
        rw [split,ps,copyParts k h.counter _ _ (carry h z) _ cp,slices]
        change _ = (List.map _ (if h.counter = k then z.ledger.entries.map Match.activePart ++
          slices k vs else slices k vs)).reverse
        by_cases same : h.counter = k <;> simp [same,flipMap,List.reverse_append]

end Obligations.Audit.BatchCounterArchive
