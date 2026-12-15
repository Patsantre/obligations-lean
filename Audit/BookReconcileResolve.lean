import Audit.BookReconcileSeparate
namespace Obligations.Audit.BookReconcile
open BookCascade BookImpute BookQuota
open BookRefund (numbers)
open BookApportion (Amounts distinct uniqueNames)
open Surety (Moment)
open ClaimTransfer.Statutory (Evidence)
set_option maxRecDepth 8192
set_option maxHeartbeats 2000000

variable (f : File) (ds : List Note)

def onlyPayments (es : List Note) :=
  ∀ d ∈ es, ∃ w i n, d = Note.payment w i n

theorem isolate (ok : validFile f) (x : Trace) (a : consistent f ds x)
    (ts : List Trace) (all : ∀ t ∈ ts, consistent f ds t) :
    ∃ es, onlyPayments es ∧ es.length ≤ ts.length ∧ consistent f (es ++ ds) x ∧
      ∀ t ∈ ts, consistent f (es ++ ds) t → x = t := by
  induction ts with
  | nil => exact ⟨[],by simp [onlyPayments],by simp,a,by simp⟩
  | cons t ts ih =>
    obtain ⟨es,p,len,m,g⟩ := ih (fun u h => all u (.tail _ h))
    by_cases eq : x = t
    · refine ⟨es,p,by simp; omega,m,?_⟩
      intro u hit h
      cases hit with
      | head => exact eq
      | tail _ mem => exact g u mem h
    obtain ⟨w,i,n,k,h,r⟩ := separate _ _ _ _ _ ok.2.1 ok.2.2.2 a.1 (all t (.head _)).1 eq
    refine ⟨.payment w i n::es,?_,by simp; omega,⟨a.1,?_⟩,?_⟩
    · intro d hit
      cases hit with
      | head => exact ⟨_,_,_,rfl⟩
      | tail _ mem => exact p d mem
    · intro d hit
      rw [List.cons_append] at hit
      cases hit with
      | head => exact ⟨k,h⟩
      | tail _ mem => exact m.2 _ mem
    intro y hit yes
    cases hit with
    | head => exact False.elim (r (yes.2 _ (.head _)).2)
    | tail _ mem => exact g y mem ⟨yes.1,fun j e => yes.2 j (.tail _ e)⟩

theorem resolvable (ok : validFile f) (x : Trace) (a : consistent f ds x) :
    ∃ es, onlyPayments es ∧ consistent f (es ++ ds) x ∧ review f (es ++ ds) = some .unique := by
  have v := ok.2.2.1
  obtain ⟨es,p,_,m,h⟩ := isolate f ds ok x a (solve f ds)
    (fun y g => (solve_exact _ _ _ v).mp g)
  refine ⟨es,p,m,?_⟩
  rw [review,if_pos ((valid_exact _).mpr ok)]
  apply congrArg some
  apply (unique _ _ v).mpr
  refine ⟨x,m,fun y g => h y ((solve_exact _ _ _ v).mpr ?_) g⟩
  exact restrict _ _ _ _ (fun d hit => List.mem_append_of_mem_right _ hit) g

end Obligations.Audit.BookReconcile
