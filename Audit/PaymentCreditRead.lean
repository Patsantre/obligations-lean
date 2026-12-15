import Audit.PaymentCreditParts

namespace Obligations.Audit.PaymentCreditRead
open PaymentCreditParts PaymentCreditWindow Delay Discharge
open Surety (Moment)
open JournalDelta CoverageMultiplicity
variable {P : Type} [DecidableEq P]
variable (h : Case String P) (cut seen : Moment)

def value (t : Moment) : List Entry → Nat
  | [] => 0
  | e::es => if e.when = t then e.amount else value t es

theorem fold (ts : List Moment) (acc : List Entry) :
    value cut (ts.foldl (post h h.whole cut seen) acc) =
      if cut ∈ ts ∧ 0 < credit h h.whole seen cut then credit h h.whole seen cut
      else value cut acc := by
  induction ts generalizing acc with
  | nil => simp
  | cons t ts ih =>
    rw [List.foldl_cons,ih]
    by_cases same : t = cut
    · subst t
      have self : cut.before cut = false := by simp [Moment.before]
      by_cases pos : 0 < credit h h.whole seen cut <;> simp [post,self,pos,value]
    by_cases future : cut.before t = true
    · simp [post,future,Ne.symm same]
    by_cases pos : 0 < credit h h.whole seen t <;> simp [post,future,pos,value,same,Ne.symm same]

theorem present (p : Subsidiary.Portion) (m : p ∈ paid h cut seen) : cut ∈ times h := by
  obtain ⟨e,mem,time,reason,⟨ref,_,_⟩,_⟩ := (memPaid ..).mp m
  rw [times,PublicActRegister.erase_members,ChoiceLossBook.mem_append]
  exact .inr (List.mem_map.mpr ⟨e,List.mem_filter.mpr
    ⟨List.mem_filter.mpr ⟨mem,by simp [ref]⟩,by simp [reason]⟩,time⟩)

theorem read (b : Book String P) (k : Target String P) (d : Duty String P) (rows : List Entry)
    (found : b.findDuty k = .ok d) (hist : b.history k cut seen = .ok h)
    (plain : ConfirmedCoverage.Plain d.case cut) (clock : seen.before cut = false)
    (start : d.case.schedule.opens ≠ cut)
    (run : b.performanceCredits k .whole cut seen = .ok rows) :
    value cut rows + priorOverlap h.schedule.units (rest h cut seen) (paid h cut seen) =
      net h.schedule.units (paid h cut seen) := by
  have frame := (b.history_preserves_facts k d cut seen h found hist).2
  have size : h.schedule.units = d.case.schedule.units := by rw [frame]
  have range : d.range .whole = .ok h.whole := by simp [Duty.range,Case.whole,size]
  have opening : h.schedule.opens = d.case.schedule.opens := by rw [frame]
  have valid : PaymentCreditWindow.valid h h.whole cut seen := by
    refine ⟨?_,?_,?_,?_,clock,Nat.zero_le _,Nat.le_refl _⟩
    · rw [frame]; exact plain.1
    · rw [frame]; exact plain.2.1
    · rw [frame]; exact plain.2.2.1
    · rw [frame]
  have law := PaymentCreditParts.amount h cut seen (by rw [opening]; exact start)
  rw [PaymentJournal.exact h h.whole cut seen b k .whole d rows found range hist valid run,fold]
  by_cases mem : cut ∈ times h
  · simp only [mem,true_and,value]
    split <;> omega
  have empty : paid h cut seen = [] :=
    List.eq_nil_iff_forall_not_mem.mpr (fun p m => mem (present h cut seen p m))
  rw [empty] at law ⊢
  have zero : net h.schedule.units [] = 0 := by
    rw [net,PortionPartitionConsistency.covered_exact]
    simp only [Nat.sub_zero]
    exact (tallyZero _ (hit [])).mpr (fun _ _ => rfl)
  rw [if_neg (fun x => mem x.1),value]
  omega

end Obligations.Audit.PaymentCreditRead
