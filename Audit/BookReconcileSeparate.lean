import Audit.BookReconcileVerdict
namespace Obligations.Audit.BookReconcile
open BookCascade BookImpute BookQuota
open BookRefund (numbers)
open BookApportion (Amounts distinct uniqueNames)
open Surety (Moment)
open ClaimTransfer.Statutory (Evidence)
set_option maxRecDepth 8192
set_option maxHeartbeats 2000000

def entry (ss : List Step) (t : Trace) (w i : String) (n : Nat) :=
  ∃ r ∈ ss.zip t, r.1.wire.id = w ∧ r.2 i = n

theorem head_entry (s : Step) (ss : List Step) (x : Amounts) (xs : Trace) (w i : String) (n : Nat) :
    entry (s::ss) (x::xs) w i n ↔ (s.wire.id = w ∧ x i = n) ∨ entry ss xs w i n := by
  change (∃ r ∈ (s,x)::ss.zip xs, _ ) ↔ _
  constructor
  · rintro ⟨r,m,h⟩
    cases m with
    | head => exact .inl h
    | tail _ a => exact .inr ⟨_,a,h⟩
  rintro (h|⟨r,m,h⟩)
  · exact ⟨_,.head _,h⟩
  exact ⟨_,.tail _ m,h⟩

theorem present (ss : List Step) (t : Trace) (w i : String) (n : Nat)
    (h : entry ss t w i n) : w ∈ numbers (BookCascade.wires ss) := by
  induction ss generalizing t with
  | nil => simp [entry,List.zip,List.zipWith] at h
  | cons s ss ih =>
    cases t with
    | nil => simp [entry,List.zip,List.zipWith] at h
    | cons x xs =>
      rcases (head_entry ..).mp h with a|a
      · rw [← a.1]; exact List.Mem.head _
      exact List.Mem.tail _ (ih _ a)

theorem separate (ks : List String) (ss : List Step) (b : Amounts) (t u : Trace)
    (sep : distinct (numbers (BookCascade.wires ss)))
    (names : ∀ s ∈ ss, ∀ i ∈ keys s.groups, i ∈ ks)
    (a : admissible ss b t) (d : admissible ss b u) (ne : t ≠ u) :
    ∃ w i n, i ∈ ks ∧ entry ss t w i n ∧ ¬entry ss u w i n := by
  induction ss generalizing b t u with
  | nil => cases t <;> cases u <;> simp_all [admissible]
  | cons s ss ih =>
    cases t with
    | nil => contradiction
    | cons x xs =>
      cases u with
      | nil => contradiction
      | cons y ys =>
        by_cases eq : x = y
        · subst y
          obtain ⟨w,i,n,m,h,g⟩ := ih _ _ _ sep.2 (fun j k => names _ (.tail _ k))
            a.2 d.2 (fun e => ne (by rw [e]))
          refine ⟨w,i,n,m,(head_entry ..).mpr (.inr h),?_⟩
          intro r
          rcases (head_entry ..).mp r with h'|h'
          · exact sep.1 (h'.1.symm ▸ present _ _ _ _ _ h)
          exact g h'
        have ex : ∃ i ∈ keys s.groups, x i ≠ y i := by
          apply Classical.byContradiction
          intro no
          apply eq
          funext i
          by_cases hit : i ∈ keys s.groups
          · exact Classical.byContradiction fun diff => no ⟨i,hit,diff⟩
          rw [a.1.2 _ hit,d.1.2 _ hit]
        obtain ⟨i,m,diff⟩ := ex
        refine ⟨s.wire.id,i,x i,names s (.head _) i m,(head_entry ..).mpr (.inl ⟨rfl,rfl⟩),?_⟩
        intro r
        rcases (head_entry ..).mp r with h|h
        · exact diff h.2.symm
        exact sep.1 (present _ _ _ _ _ h)

end Obligations.Audit.BookReconcile
