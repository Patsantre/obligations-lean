import Audit.MovePrefix

namespace Obligations.Audit.ChainWindow
open ClaimTransfer SeriesOpening LedgerGrid ChainFlow
open Surety (Moment)
variable {P I : Type} [DecidableEq P] [DecidableEq I]
variable (c : Series String P I) (t cut : Moment)

theorem splitOrder (xs ys : List (Row String P I)) (order : PaymentPrefix.sorted (xs ++ ys)) :
    ∀ x ∈ xs, ∀ y ∈ ys, x.time.before y.time = true := by
  induction xs with
  | nil => simp
  | cons x xs ih =>
    rw [List.cons_append,PaymentPrefix.sorted] at order
    intro z m y n
    rcases List.mem_cons.mp m with rfl | m
    · exact order.1 y (List.mem_append_of_mem_right _ n)
    exact ih order.2 z m y n

theorem payments (xs ys : List (Row String P I)) (le : cut.before t = false)
    (short : c.base.paymentRows t = .ok xs) (long : c.base.paymentRows cut = .ok ys) :
    ∃ tail, ys = xs ++ tail ∧ ∀ r ∈ tail, t.before r.time = true := by
  have sx := VisiblePayments.preserves _ _ _ _ PaymentPrefix.sorted trivial PaymentPrefix.insert _ _ short
  have sy := VisiblePayments.preserves _ _ _ _ PaymentPrefix.sorted trivial PaymentPrefix.insert _ _ long
  have left := VisiblePayments.exact _ _ _ _ _ _ short
  have right := VisiblePayments.exact _ _ _ _ _ _ long
  have sub (x) (m : x ∈ xs) : x ∈ ys := by
    obtain ⟨mem,id,date,op⟩ := (left x).mp m
    exact (right x).mpr ⟨mem,id,by simp [Moment.before] at date le ⊢; omega,op⟩
  have back (x) (m : x ∈ ys) (h : t.before x.time = false) : x ∈ xs := by
    obtain ⟨mem,id,_,op⟩ := (right x).mp m
    exact (left x).mpr ⟨mem,id,h,op⟩
  obtain ⟨tail,eq⟩ := PaymentPrefix.initial xs ys sx sy sub (by
    intro x m y n lt
    have d := ((left x).mp m).2.2.1
    exact back y n (by simp [Moment.before] at d lt ⊢; omega))
  refine ⟨tail,eq,?_⟩
  intro r m
  cases h : t.before r.time with
  | true => rfl
  | false =>
    subst ys
    have n := back r (List.mem_append_of_mem_right _ m) h
    have bad := splitOrder xs tail sy r n r m
    simp [Moment.before] at bad

theorem continueAt (a b : State c)
    (le : cut.before t = false) (short : c.atTime t = .ok a) (long : c.atTime cut = .ok b) :
    ∃ ps rs, resumeFrom c ps rs a = .ok b ∧
      ∀ r ∈ rs, r ∈ c.base.payments ∧ VisiblePayments.visible c.base.claim.id c.base.opening cut
        c.base.opensBeforeEntries r ∧ t.before r.time = true := by
  rw [eq_compute] at short long
  unfold compute at short long
  obtain ⟨xs,m,u⟩ := (FileFlow.bind_ok ..).mp short
  obtain ⟨ys,n,v⟩ := (FileFlow.bind_ok ..).mp long
  obtain ⟨rs,h,run⟩ := (FileFlow.bind_ok ..).mp u
  obtain ⟨us,k,full⟩ := (FileFlow.bind_ok ..).mp v
  obtain ⟨ps,rfl,after⟩ := MovePrefix.anyTime c t cut xs ys le m n
  obtain ⟨tail,rfl,later⟩ := payments c t cut rs us le h k
  have left (p) (mem : p ∈ xs) (r) (z : r ∈ tail) : r.time.before p.proposal.move.effective = false := by
    have d := MoveDates.visible c t xs m p mem
    have f := later r z
    simp [Moment.before] at d f ⊢; omega
  have right (r) (z : r ∈ rs) (p) (mem : p ∈ ps) : r.time.before p.proposal.move.effective = true := by
    have d := ((VisiblePayments.exact _ _ _ _ _ _ h r).mp z).2.2.1
    have f := after p mem
    simp [Moment.before] at d f ⊢; omega
  change resumeFrom c xs rs (start c) = .ok a at run
  change resumeFrom c (xs ++ ps) (rs ++ tail) (start c) = .ok b at full
  rw [Timeline.joinRuns c xs ps rs tail _ left right,run,FileFlow.ok_bind] at full
  refine ⟨ps,tail,full,?_⟩
  intro r z
  have row := (VisiblePayments.exact _ _ _ _ _ _ k r).mp (List.mem_append_of_mem_right _ z)
  exact ⟨row.1,row.2,later r z⟩

theorem nonempty (a : State c) (late : t.before c.base.proposal.move.effective = false)
    (short : c.atTime t = .ok a) : a.stages ≠ [] := by
  obtain ⟨_,_,_,_,_,⟨_,eq,_⟩,_⟩ := OpeningTrace.report c t a late short
  rw [eq]; simp

theorem monotone (a b : State c) (late : t.before c.base.proposal.move.effective = false)
    (le : cut.before t = false) (short : c.atTime t = .ok a) (long : c.atTime cut = .ok b) :
    Progress c a b := by
  obtain ⟨ps,rs,run,_⟩ := continueAt c t cut a b le short long
  exact resume c ps rs a b (nonempty c t a late short) run

end Obligations.Audit.ChainWindow
