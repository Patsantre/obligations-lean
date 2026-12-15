import Audit.BookReconcileRows
namespace Obligations.Audit.BookReconcile
open BookCascade BookImpute BookQuota
open BookRefund (numbers)
open BookApportion (Amounts distinct uniqueNames)
open Surety (Moment)
open ClaimTransfer.Statutory (Evidence)
set_option maxRecDepth 8192
set_option maxHeartbeats 2000000

def options (s : Step) (b : Amounts) :=
  (rows (candidates b s.groups s.wire.units) (keys s.groups)).filter fun x =>
    check (view b s.groups) s.wire.units (view x s.groups)

theorem step_exact (s : Step) (b x : Amounts) (ok : distinct (keys s.groups)) :
    x ∈ options s b ↔ allowed b s x := by
  rw [options,List.mem_filter,check_exact]
  constructor
  · exact fun h => ⟨h.2,outside_rows _ _ _ h.1⟩
  exact fun h => ⟨in_rows _ _ _ ok (included _ _ _ _ h.1) h.2,h.1⟩

def search : List Step → Amounts → List Trace
  | [],_ => [[]]
  | s::ss,b => (options s b).bind fun x => (search ss (reduceBy b x)).map (List.cons x)

theorem exhaustive (ss : List Step) (b : Amounts) (t : Trace) (ok : wellFormed ss) :
    t ∈ search ss b ↔ admissible ss b t := by
  induction ss generalizing b t with
  | nil => cases t <;> simp [search,admissible]
  | cons s ss ih =>
    have tail : wellFormed ss := fun j m => ok j (.tail _ m)
    cases t with
    | nil => simp [search,BookRefund.bind_mem,List.mem_map,admissible]
    | cons x xs =>
      rw [search,BookRefund.bind_mem,admissible]
      constructor
      · rintro ⟨y,a,m⟩
        obtain ⟨ys,h,e⟩ := List.mem_map.mp m
        cases e
        exact ⟨(step_exact _ _ _ (ok s (.head _))).mp a,(ih _ _ tail).mp h⟩
      rintro ⟨h,a⟩
      exact ⟨x,(step_exact _ _ _ (ok s (.head _))).mpr h,
        List.mem_map.mpr ⟨xs,(ih _ _ tail).mpr a,rfl⟩⟩

def signature : List Step → Trace → List Tiers
  | s::ss,x::xs => view x s.groups :: signature ss xs
  | _,_ => []

theorem faithful (ss : List Step) (b : Amounts) (t u : Trace)
    (a : admissible ss b t) (d : admissible ss b u) (e : signature ss t = signature ss u) :
    t = u := by
  induction ss generalizing b t u with
  | nil => cases t <;> cases u <;> simp_all [admissible]
  | cons s ss ih =>
    cases t with
    | nil => contradiction
    | cons x xs =>
      cases u with
      | nil => contradiction
      | cons y ys =>
        obtain ⟨f,r⟩ := List.cons.inj e
        have eq : x = y := by
          funext i
          by_cases m : i ∈ keys s.groups
          · exact equal_on _ _ _ f i m
          exact (a.1.2 i m).trans (d.1.2 i m).symm
        subst y
        rw [ih _ _ _ a.2 d.2 r]

end Obligations.Audit.BookReconcile
