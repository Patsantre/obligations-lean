import Audit.BookRevisitNotice
namespace Obligations.Audit.BookRevisit
open IndependentGuarantee.Variation ReturnCapacity ReturnRegister
open BookPayers (Slice extract completes)
set_option maxRecDepth 8192
set_option maxHeartbeats 2000000
variable {K : Type} [DecidableEq K]
variable (ls : List (RecoveryLine K)) (old new : List (Row K))

open DatedObservations
variable (ps : List (Posting K))

def loss (t : Moment) (i : K) := direct new t i + used ps t i - gross ls t i

def conflicts :=
  (origin :: dates ls new).bind fun t =>
    ((ids ls new).filter (fun k => decide (0 < loss ls new ps t k))).map
      (fun i => (t,i,loss ls new ps t i))

theorem binding {A B : Type} (xs : List A) (f : A → List B) (b : B) :
    b ∈ xs.bind f ↔ ∃ a ∈ xs, b ∈ f a := by
  induction xs with
  | nil => simp [List.bind]
  | cons x xs ih =>
    change b ∈ f x ++ xs.bind f ↔ _
    rw [ChoiceLossBook.mem_append,ih]
    simp

theorem entry (t : Moment) (i : K) (n : Nat) :
    (t,i,n) ∈ conflicts ls new ps ↔
      t ∈ origin :: dates ls new ∧ i ∈ ids ls new ∧ 0 < loss ls new ps t i ∧
        n = loss ls new ps t i := by
  rw [conflicts,binding]
  simp only [List.mem_map,List.mem_filter,decide_eq_true_iff,Prod.mk.injEq]
  constructor
  · rintro ⟨a,m,b,⟨l,h⟩,rfl,rfl,rfl⟩
    exact ⟨m,l,h,rfl⟩
  rintro ⟨m,l,h,rfl⟩
  exact ⟨_,m,_,⟨l,h⟩,rfl,rfl,rfl⟩

theorem clear_iff (h : refines old new) (ok : Legal ls old ps) :
    conflicts ls new ps = [] ↔ Legal ls new ps := by
  constructor
  · intro none
    refine ⟨transfer _ _ _ _ ok h.1,fun t i => ?_⟩
    by_cases m : i ∈ ids ls new
    · obtain ⟨a,ma,_,e⟩ := representative (dates ls new) t
      obtain ⟨g,d,_⟩ := stable ls new a t e
      have u : used ps a i = used ps t i := by
        apply same (fun r : Posting K => r.row.atTime) (fun r => r.share i) ps
        intro x mx
        apply e
        apply List.mem_append_of_mem_right
        rw [←h.1,←ok.1.1]
        simpa only [List.map_map,Function.comp] using mx
      rw [←g,←d,←u]
      apply Nat.le_of_not_lt
      intro bad
      have pos : 0 < loss ls new ps a i := Nat.sub_pos_of_lt bad
      have mem := (entry ls new ps a i _).mpr ⟨ma,m,pos,rfl⟩
      rw [none] at mem
      cases mem
    have off : i ∉ new.filterMap Reimbursement.demand := fun hit =>
      m ((mem_keys ..).mpr (List.mem_append_of_mem_right _ hit))
    rw [outside _ _ _ off]
    have := ok.2 t i
    omega
  intro good
  cases e : conflicts ls new ps with
  | nil => rfl
  | cons a tail =>
    obtain ⟨t,i,n⟩ := a
    have mem : (t,i,n) ∈ conflicts ls new ps := by rw [e];exact .head _
    have p := ((entry ..).mp mem).2.2.1
    unfold loss at p
    have := good.2 t i
    omega

end Obligations.Audit.BookRevisit
