import Audit.BookSharedSourcesFast
namespace Obligations.Audit.BookSharedSources
open BookPriority BookSourceOrders
set_option maxRecDepth 4096
set_option maxHeartbeats 3000000

variable {Y K : Type} [DecidableEq K]
variable (rs : List (Row Y K)) (m : Mode) (sig : Y → SuretyConsistency.FilingBounds)

theorem fromPath (a : Branch Y K) (i : a ∈ paths rs) :
    a.row ∈ rs ∧ ∀ ts : List (Row Y K), a.row ∈ ts → a ∈ paths ts := by
  obtain ⟨r,h,g⟩ := (bindMem ..).mp i
  obtain ⟨t,w,rfl⟩ := List.mem_map.mp g
  exact ⟨h,fun ts e => (bindMem ..).mpr ⟨r,e,List.mem_map.mpr ⟨t,w,rfl⟩⟩⟩

theorem subset (ts : List (Row Y K)) (inc : ∀ r ∈ ts, r ∈ rs) (f : Assignment K) (v : valid rs f) :
    valid ts f := ⟨v.1,fun r h => v.2 r (inc r h)⟩

theorem retain (ts : List (Row Y K)) (inc : ∀ r ∈ ts, r ∈ rs) (a : Branch Y K)
    (i : a ∈ live rs) (e : a.row ∈ ts) : a ∈ live ts := by
  obtain ⟨p,f,v,t⟩ := (liveExact ..).mp i
  exact (liveExact ..).mpr ⟨(fromPath rs a p).2 ts e,f,subset rs ts inc f v,t⟩

theorem twoRows (h : check rs m sig = false) :
    ∃ x ∈ rs, ∃ y ∈ rs, agrees (background [x,y]) = true ∧ check [x,y] m sig = false := by
  obtain ⟨a,i,b,j,bad⟩ := (rejection ..).mp h
  obtain ⟨p,f,v,_⟩ := (liveExact ..).mp i
  have x := (fromPath rs a p).1
  have y := (fromPath rs b ((liveExact ..).mp j).1).1
  have inc : ∀ r ∈ [a.row,b.row], r ∈ rs := by
    intro r e
    simp only [List.mem_cons,List.not_mem_nil,or_false] at e
    rcases e with rfl|rfl <;> assumption
  exact ⟨_,x,_,y,(backgroundExact ..).mpr ⟨f,subset rs _ inc f v⟩,
    (rejection ..).mpr ⟨a,retain rs _ inc a i (by simp),b,retain rs _ inc b j (by simp),bad⟩⟩

theorem unknownFree (a : K × Status) (h : a ∈ background rs) : a.2 ≠ .unknown := by
  obtain ⟨r,_,e⟩ := (bindMem ..).mp h
  obtain ⟨i,_,u⟩ := (filterMem ..).mp e
  split at u
  · cases u
  rename_i ne
  cases u
  exact ne

theorem inputClash : agrees (background rs) = false ↔
    ∃ x ∈ rs, ∃ y ∈ rs, ∃ i j, x.key i = y.key j ∧ x.question.data i ≠ .unknown ∧
      y.question.data j ≠ .unknown ∧ x.question.data i ≠ y.question.data j := by
  rw [← Bool.not_eq_true,agrees]
  simp only [List.all_eq_true,Bool.and_eq_true,decide_eq_true_eq]
  constructor
  · intro h
    apply Classical.byContradiction
    intro no
    apply h
    intro a m
    refine ⟨unknownFree rs a m,?_⟩
    intro b n eq
    obtain ⟨x,hx,p⟩ := (bindMem ..).mp m
    obtain ⟨y,hy,t⟩ := (bindMem ..).mp n
    obtain ⟨i,_,u⟩ := (filterMem ..).mp p
    obtain ⟨j,_,w⟩ := (filterMem ..).mp t
    split at u
    · cases u
    split at w
    · cases w
    rename_i ne ge
    cases u; cases w
    exact Classical.byContradiction fun diff => no ⟨x,hx,y,hy,i,j,eq,ne,ge,diff⟩
  rintro ⟨x,hx,y,hy,i,j,eq,u,w,ne⟩ ok
  have hit (r : Row Y K) (m : r ∈ rs) (l : Level) (g : r.question.data l ≠ .unknown) :
      (r.key l,r.question.data l) ∈ background rs :=
    (bindMem ..).mpr ⟨r,m,(filterMem ..).mpr ⟨l,allLevels l,if_neg g⟩⟩
  exact ne ((ok _ (hit x hx i u)).2 _ (hit y hy j w) eq)

end Obligations.Audit.BookSharedSources
