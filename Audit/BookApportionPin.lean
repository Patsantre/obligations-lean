import Audit.BookApportionReceipts
namespace Obligations.Audit.BookApportion
open EvidenceCopies
set_option maxRecDepth 8192
set_option maxHeartbeats 2000000
set_option synthInstance.maxSize 512
open BookIndemnity

variable (p : String) (f : Allocation) (c : Amounts) (j : String) (ks : List String)
  (r : Line) (rs : Book)

def put (x : Amounts) (m : Matrix) : Matrix :=
  fun k => if k = r.key then x else m k

theorem prepend (x : Amounts) (m : Matrix) (sep : Separate (r::rs)) (pool : r.body.pool = p)
    (row : sum x ks = f r.key) (le : ∀ i ∈ ks, x i ≤ c i)
    (ok : fits p f (fun i => c i - x i) ks rs m) :
    fits p f c ks (r::rs) (put r x m) := by
  constructor
  · intro y mem
    cases mem with
    | head => simp [put,draw,pool,row]
    | tail _ t => simpa [put,sep.1 y t] using ok.1 y t
  intro i mem
  rw [total,if_pos pool,same_total rs p _ (column m i) (fun y t => by simp [column,put,sep.1 y t])]
  have b := le i mem
  have d := ok.2 i mem
  simp only [column,put,if_true] at *
  omega

theorem choose_row (hd : distinct (j::ks)) (n : Nat) (a : Nat)
    (b : n ≤ c j) (le : n ≤ a) (enough : a ≤ n + sum c ks) :
    ∃ x : Amounts, x j = n ∧ sum x (j::ks) = a ∧ ∀ i ∈ j::ks, x i ≤ c i := by
  let x : Amounts := fun k => if k = j then n else level c (a-n) ks k
  have eq (k) (t : k ∈ ks) : x k = level c (a-n) ks k :=
    if_neg (by rintro rfl; exact hd.1 t)
  have e : x j = n := if_pos rfl
  refine ⟨x,e,?_,?_⟩
  · rw [sum,e,same ks _ _ eq,filled _ _ hd.2]
    omega
  intro k t
  cases t with
  | head => rw [e]; exact b
  | tail _ m => rw [eq k m]; exact limited ..

theorem pin_exact (sep : Separate (r::rs)) (pool : r.body.pool = p) (hd : distinct (j::ks))
    (n : Nat) :
    (∃ m, fits p f c (j::ks) (r::rs) m ∧ m r.key j = n) ↔
    total p (atKey f) (r::rs) ≤ sum c (j::ks) ∧ n ≤ c j ∧ n ≤ f r.key ∧
      f r.key ≤ n + sum c ks := by
  constructor
  · rintro ⟨m,h,rfl⟩
    have cap := (criterion _ _ _ _ _ sep hd).mp ⟨m,h⟩
    have row := h.1 r (.head _)
    rw [sum,draw,if_pos pool] at row
    have bound (i) (mem : i ∈ j::ks) : m r.key i ≤ c i := by
      have z := h.2 i mem
      rw [total,if_pos pool,column] at z
      omega
    have e := delta ks (m r.key) c (fun i t => bound i (.tail _ t))
    exact ⟨cap,bound _ (.head _),by omega,by omega⟩
  rintro ⟨cap,b,le,enough⟩
  obtain ⟨x,e,row,h⟩ := choose_row c j ks hd n _ b le enough
  have d := delta (j::ks) x c h
  rw [total,if_pos pool,atKey] at cap
  have rem : total p (atKey f) rs ≤ sum (fun i => c i - x i) (j::ks) := by omega
  obtain ⟨m,ok⟩ := (criterion p f _ _ rs sep.2 hd).mpr rem
  exact ⟨_,prepend _ _ _ _ _ _ _ _ sep pool row h ok,by simp [put,e]⟩

end Obligations.Audit.BookApportion
