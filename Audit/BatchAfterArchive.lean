import Audit.BatchAfterCalendar

namespace Obligations.Audit.BatchAfterArchive
open Consistency Composition BatchTimeline BatchPayments BatchSettlement BatchMixedPayments
open BatchHandovers BatchTitleBook BatchIdentityFields BatchAssigned BatchAfterSetoff
open BatchWires (unique filters)
open Surety (Moment)
open WireConsistency (Reading)
variable {I P Q R : Type} [DecidableEq P]

theorem inactive (xs ys : List String) (f : String → Bool)
    (h : ∀ i ∈ ys, i ∈ xs ∨ f i = false) :
    (unique (xs ++ ys)).filter f = (unique xs).filter f := by
  induction xs generalizing f with
  | nil =>
    have none : ∀ i ∈ unique ys, f i = false := by
      intro i mem
      exact (h i ((BatchWires.member ..).mp mem)).resolve_left (by simp)
    simp only [List.nil_append,unique,List.filter]
    generalize unique ys = vs at *
    induction vs with
    | nil => rfl
    | cons i vs ih =>
      rw [List.filter,none i (List.mem_cons_self ..)]
      exact ih (fun j m => none j (List.mem_cons_of_mem _ m))
  | cons i xs ih =>
    have same := ih (fun j => (j != i) && f j) (by
      intro j m
      rcases h j m with old|off
      · rcases List.mem_cons.mp old with eq|tail
        · exact Or.inr (by simp [eq])
        · exact Or.inl tail
      · exact Or.inr (by simp [off]))
    change (unique (i :: (xs ++ ys))).filter f = _
    simp only [unique,List.filter,filters,same]

variable (plan : String → Line P Q R) (docs : List String)
  (source : String → BatchRepayments.Payment P) (ids added : List String)
  (k : String) (day : Nat)

def future := ∀ i ∈ added, i ∈ ids ∨ day < (source i).day

theorem visible (h : future source ids added day) :
    let f := BatchRepayments.eligible plan docs day source
    (unique (ids ++ added)).filter f = (unique ids).filter f := by
  apply inactive
  intro i mem
  rcases h i mem with old|later
  · exact Or.inl old
  · exact Or.inr (by simp [BatchRepayments.eligible,Nat.not_le_of_lt later])

theorem filtered (xs : List String) :
    let f := BatchRepayments.eligible plan docs day source
    BatchClaimChain.collect plan docs day source k (xs.filter f) =
      BatchClaimChain.collect plan docs day source k xs ∧
    BatchRepayments.collect plan docs day source k (xs.filter f) =
      BatchRepayments.collect plan docs day source k xs := by
  induction xs with
  | nil => exact ⟨rfl,rfl⟩
  | cons i xs ih =>
    cases h : BatchRepayments.eligible plan docs day source i <;>
      simp [List.filter,h,BatchClaimChain.collect,BatchRepayments.collect,ih.1,ih.2]

variable (c : Cash P Q R) (q : BatchAssigned.Request P) (reading : Reading)
  (a : Assessment (BatchParagraphs.Input P) Unit) (rs : List Answer) (x : Base I P)
  (z : AssignedSetoff.Result P)

theorem prior (h : future source ids added day) :
    ledger plan docs source (ids ++ added) k q rs z day =
      ledger plan docs source ids k q rs z day := by
  have eq : BatchRepayments.follow plan docs day source (ids ++ added) =
      BatchRepayments.follow plan docs day source ids := by
    funext j
    unfold BatchRepayments.follow
    rw [← (filtered plan docs source j day (unique (ids ++ added))).2,
        visible plan docs source ids added day h,(filtered plan docs source j day (unique ids)).2]
  unfold ledger raw
  rw [eq]

theorem fixed (h : future source ids added (q.day-1)) :
    statement plan docs source (ids ++ added) k q = statement plan docs source ids k q := by
  unfold statement
  rw [← (filtered plan docs source k (q.day-1) (unique (ids ++ added))).1,
      visible plan docs source ids added _ h,(filtered plan docs source k (q.day-1) (unique ids)).1]

variable (src : BatchTiming.Source P) (cut : Moment) (s : Archive P)
  (req : I → BatchIdentityFields.Request P)

theorem extend (valid : scope plan docs source ids k c q reading a)
    (futureDocs : future source ids added (q.day-1)) (fresh : q.notice.id ∉ added)
    (w : BatchAssignedBook.result plan docs source ids k c q reading a rs x z src cut s req) :
    BatchAssignedBook.result plan docs source (ids ++ added) k c q reading a rs x z src cut s req ∧
    ∀ d, q.day ≤ d → BatchAfterSetoff.final plan docs source (ids ++ added) k c q a rs x z d := by
  obtain ⟨keys,line,time,before,diff,first,second,other,pos,ready,date,_⟩ := valid
  have same := fixed plan docs source ids added k q futureDocs
  have eq : facts plan docs source (ids ++ added) k c q reading =
      facts plan docs source ids k c q reading := by unfold facts; rw [same]
  obtain ⟨_,_,_,_,_,_,ok⟩ := w.2.1
  have run := (AssignedBar.witness _ _ date).mp ok.1
  have next : scope plan docs source (ids ++ added) k c q reading a := by
    refine ⟨keys,line,time,before,diff,first,?_,other,pos,?_,?_⟩
    · simp [ChoiceLossBook.mem_append,second,fresh]
    · rw [same]; exact ready
    · rw [eq]; exact ⟨date,z,run⟩
  rw [← eq] at run
  have joint := BatchAssigned.agree plan docs source (ids ++ added) k c q reading a rs x z
    src cut s req next w.1 run
  have result : BatchAssignedBook.result plan docs source (ids ++ added) k c q reading a rs x z
      src cut s req := ⟨w.1,joint,BatchAssignedBook.balance _ _ _ _ _ _ _ _ _ _ _ _ line joint⟩
  exact ⟨result,fun d le => BatchAfterSetoff.agree plan docs source (ids ++ added) k c q reading
    a rs x z d src cut s req line (Nat.lt_of_le_of_lt (Nat.zero_le _) time) le result⟩

end Obligations.Audit.BatchAfterArchive
