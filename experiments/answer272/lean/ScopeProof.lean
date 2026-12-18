import Conditions
import Correct

/-! Свидетель области, условия остановки и связь ответа с предложением.
Вся эта часть используется только для доказательств. -/
namespace Ledger
namespace Audit
set_option autoImplicit false
set_option maxHeartbeats 5000000

def spread : Row → Sheet → Sheet
  | [],_ => []
  | x::xs,rows => rows.map (List.cons x) ++ spread xs rows
def box : Sheet → Sheet
  | [] => [[]]
  | xs::axes => spread xs (box axes)

theorem spread_nil (xs : Row) (s : Sheet) : [] ∉ spread xs s := by
  induction xs with
  | nil => simp [spread]
  | cons x xs ih => simp [spread,in_sum,List.mem_map,ih]

theorem spread_cons (x : Nat) (xs tail : Row) (s : Sheet) :
    x::tail ∈ spread xs s ↔ xs.contains x = true ∧ tail ∈ s := by
  induction xs with
  | nil => simp [spread,List.contains,List.elem]
  | cons a xs ih =>
    simp only [spread,in_sum,List.mem_map,ih,List.cons.injEq]
    by_cases e : x = a
    · subst a
      simp [List.contains,List.elem,or_iff_left_of_imp (fun t => And.right t)]
    · have ne : (x == a) = false := by
        cases h : (x == a) with
        | false => rfl
        | true => exact False.elim (e (eq_of_beq h))
      simp [List.contains,List.elem,ne,Ne.symm e]

theorem grid_iff (axes : Sheet) (v : Facts) : v ∈ box axes ↔ grid axes v = true := by
  induction axes generalizing v with
  | nil => cases v <;> simp [box,grid]
  | cons a as ih =>
    cases v with
    | nil => simp [box,grid,spread_nil]
    | cons x xs => simp only [box,grid,spread_cons,ih,Bool.and_eq_true]

abbrev Boundary := Facts → Option Stop
def reason : Gate → Option Stop
  | .ready .. => none
  | .stop s _ => some s

def readable (cols : Row) (q : Ask) (r : Row) : Bool :=
  match q r with
  | .value d => decide (d.values.map some = cols.map (fun i => r.get? i))
  | .divided => false
  | _ => true

def inspectGate (check : Boundary) (width : Nat) (cols : Row) (k : Guard) (v : Facts) : Bool :=
  decide (reason (k v) = check v) &&
  match k v with
  | .stop .. => true
  | .ready m q _ => (image m).all (fun r => r.length == width && readable cols q r)

def Structural (check : Boundary) (width : Nat) (cols : Row) (k : Guard) (v : Facts) :=
  reason (k v) = check v ∧
  (check v = none ↔ ∃ s, accepts (k v) s = true) ∧
  (∀ m q b, k v = .ready m q b → ∀ r, Licensed m r →
    r.length = width ∧ readable cols q r = true) ∧
  (∀ s d, answer (k v) s = some (.value d) →
    d.values.length = cols.length ∧
    (∀ r ∈ s, d.values.map some = cols.map (fun i => r.get? i)))

theorem grammar (check : Boundary) (w : Nat) (cols : Row) (k : Guard) (v : Facts)
    (tested : inspectGate check w cols k v = true) : Structural check w cols k v := by
  unfold inspectGate at tested
  obtain ⟨matched,checks⟩ := Bool.and_eq_true _ _ |>.mp tested
  have eq := of_decide_eq_true matched
  unfold Structural
  refine ⟨eq,?_,?_,?_⟩
  · rw [← eq,← (document k v).1]
    cases k v <;> simp [reason,admissible]
  · intro m q b h r hlic
    rw [h] at checks
    have ok := List.all_eq_true.mp checks r ((unfolds m r).mp hlic)
    simpa using ok
  · intro s d h
    cases g : k v with
    | stop _ _ => simp [g,answer] at h
    | ready m q b =>
      rw [g] at checks
      obtain ⟨exactS,allS⟩ := ((document k v).2 m q b g).2.1 s d |>.mp h
      have each : ∀ r ∈ s, d.values.map some = cols.map (fun i => r.get? i) := by
        intro r mem
        have permitted := (exactS r).mp mem
        have ok := List.all_eq_true.mp checks r ((unfolds m r).mp permitted)
        have u := allS r permitted
        have read := (Bool.and_eq_true ..).mp ok |>.2
        simpa only [readable,u,decide_eq_true_eq] using read
      obtain ⟨r,hr⟩ := available m
      have sizes := congrArg List.length (each r ((exactS r).mpr hr))
      exact ⟨by simpa using sizes, each⟩

def Certified (k : Guard) (axes : Sheet) (check : Boundary) (w : Nat) (cols : Row) :=
  DocumentLaw k ∧
  (∃ v, grid axes v = true ∧ ∃ s, accepts (k v) s = true) ∧
  ∀ v, grid axes v = true → Structural check w cols k v

theorem certify (k : Guard) (axes : Sheet) (check : Boundary) (w : Nat) (cols : Row) (v : Facts)
    (member : grid axes v = true) (live : admissible (k v) = true)
    (all : (box axes).all (inspectGate check w cols k) = true) :
    Certified k axes check w cols := by
  refine ⟨document k,⟨v,member,(document k v).1.mp live⟩,?_⟩
  intro x hx
  exact grammar check w cols k x (List.all_eq_true.mp all x ((grid_iff ..).mpr hx))

end Audit
end Ledger
