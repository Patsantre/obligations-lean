import Audit.BookQuotaAssign
namespace Obligations.Audit.BookQuota
open BookCascade BookImpute
open BookRefund (numbers)
open BookApportion (Amounts distinct uniqueNames)
open Surety (Moment)
open ClaimTransfer.Statutory (Evidence)
set_option maxRecDepth 8192
set_option maxHeartbeats 2000000

abbrev Trace := List Amounts

def admissible : List Step → Amounts → Trace → Prop
  | [],_,[] => True
  | s::ss,b,x::xs => allowed b s x ∧ admissible ss (reduceBy b x) xs
  | _,_,_ => False

def ledger (high : Bool) : List Step → Amounts → Trace
  | [],_ => []
  | s::ss,b => pay high b s :: ledger high ss (reduceBy b (pay high b s))

variable (ss : List Step) (b : Amounts)

theorem exists_trace (high : Bool) (h : wellFormed ss) :
    admissible ss b (ledger high ss b) := by
  induction ss generalizing b with
  | nil => trivial
  | cons s ss ih =>
    exact ⟨realized _ _ s (h s (.head _)),ih _ (fun t m => h t (.tail _ m))⟩

theorem exact_trace (h : wellFormed ss) (e : ledger false ss b = ledger true ss b) :
    ∃ out, result ss b = .ok out := by
  induction ss generalizing b with
  | nil => exact ⟨_,rfl⟩
  | cons s ss ih =>
    obtain ⟨a,r⟩ := List.cons.inj e
    have ok := h s (.head _)
    have v := congrArg (fun x => view x s.groups) a
    simp only [pay,give_view _ _ _ _ ok] at v
    have f := coincide _ _ v
    have g := realized true b s ok
    have eq : pay true b s = allocate s b :=
      ((allocation _ _ _ _ ok).mp ⟨forced _ _ _ f g.1,g.2⟩).2
    rw [a,eq] at r
    rw [result,(clean ..).mpr f]
    exact ih _ (fun t m => h t (.tail _ m)) r

theorem determined (h : wellFormed ss) (out : Amounts) (e : result ss b = .ok out)
    (xs ys : Trace) (x : admissible ss b xs) (y : admissible ss b ys) : xs = ys := by
  induction ss generalizing b xs ys with
  | nil => cases xs <;> cases ys <;> simp_all [admissible]
  | cons s ss ih =>
    cases xs with
    | nil => contradiction
    | cons i xs =>
      cases ys with
      | nil => contradiction
      | cons j ys =>
        rw [result] at e
        split at e
        · contradiction
        rename_i clear
        have eq (z : Amounts) (a : allowed b s z) : z = allocate s b :=
          ((allocation _ _ _ _ (h s (.head _))).mp
            ⟨forced _ _ _ ((clean ..).mp clear) a.1,a.2⟩).2
        have f := x.2
        have g := y.2
        rw [eq i x.1] at f ⊢
        rw [eq j y.1] at g ⊢
        exact congrArg _ (ih _ (fun t m => h t (.tail _ m)) e _ _ f g)

theorem unique_iff (h : wellFormed ss) :
    (∀ xs ys, admissible ss b xs → admissible ss b ys → xs = ys) ↔
    BookRefine.factor ss b = 1 := by
  rw [BookRefine.original _ _ h]
  constructor
  · intro u
    exact exact_trace _ _ h (u _ _ (exists_trace _ _ _ h) (exists_trace _ _ _ h))
  rintro ⟨out,e⟩
  exact determined _ _ h _ e

end Obligations.Audit.BookQuota
