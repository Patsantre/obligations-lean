import Audit.BookSharedSourcesFacts
namespace Obligations.Audit.BookSharedSources
open BookPriority BookSourceOrders
set_option maxRecDepth 4096
set_option maxHeartbeats 3000000

variable {K Y : Type}

def traces (key : Level → K) : List Level → List (Result × Pins K)
  | [] => [(.exhausted,[])]
  | i::xs => (.chosen i,[(key i,.applicable)]) :: (.excluded i,[(key i,.excluded)]) ::
      (traces key xs).map fun t => (t.1,(key i,.absent)::t.2)

theorem length (key : Level → K) (xs : List Level) :
    (traces key xs).length = 2*xs.length + 1 := by
  induction xs with
  | nil => rfl
  | cons i xs ih => simp only [traces,List.length_cons,List.length_map,ih]; omega

theorem traceExact (key : Level → K) (xs : List Level) (f : Assignment K)
    (ok : full f) (z : Result) :
    search (f ∘ key) xs = z ↔ ∃ ps, (z,ps) ∈ traces key xs ∧ fits f ps := by
  induction xs with
  | nil => simp [search,traces,fits,eq_comm,and_assoc]
  | cons i xs ih =>
    rw [search,Function.comp_apply]
    constructor
    · intro e
      cases a : f (key i) with
      | absent =>
        rw [a] at e
        obtain ⟨ps,m,g⟩ := ih.mp e
        refine ⟨(key i,.absent)::ps,.tail _ (.tail _ ?_),(headPin ..).mpr ⟨a,g⟩⟩
        exact List.mem_map.mpr ⟨(z,ps),m,rfl⟩
      | applicable =>
        simp only [a] at e
        subst z
        exact ⟨_,.head _,by simp [fits,a]⟩
      | excluded =>
        simp only [a] at e
        subst z
        exact ⟨_,.tail _ (.head _),by simp [fits,a]⟩
      | unknown => exact (ok _ a).elim
    rintro ⟨ps,m,g⟩
    simp only [traces,List.mem_cons,Prod.mk.injEq] at m
    rcases m with ⟨rfl,rfl⟩|⟨rfl,rfl⟩|m
    · rw [((headPin ..).mp g).1]
    · rw [((headPin ..).mp g).1]
    obtain ⟨⟨u,p⟩,b,e⟩ := List.mem_map.mp m
    cases e
    obtain ⟨a,h⟩ := (headPin ..).mp g
    rw [a]
    exact ih.mpr ⟨_,b,h⟩

structure Branch (Y K : Type) where
  row : Row Y K
  outcome : Result
  requires : Pins K

def paths (rs : List (Row Y K)) :=
  rs.bind fun r => (traces r.key (route r.question.origin)).map fun t => Branch.mk r t.1 t.2

def occurs (rs : List (Row Y K)) (f : Assignment K) (r : Row Y K) (z : Result) :=
  r ∈ rs ∧ justified r.question (f ∘ r.key) z

theorem explains (rs : List (Row Y K)) (f : Assignment K) (ok : valid rs f)
    (r : Row Y K) (z : Result) :
    occurs rs f r z ↔ ∃ ps, ⟨r,z,ps⟩ ∈ paths rs ∧ fits f ps := by
  rw [occurs,BookSourceOrders.applies,traceExact _ _ _ ok.1]
  constructor
  · rintro ⟨m,_,ps,b,g⟩
    exact ⟨ps,(bindMem ..).mpr ⟨r,m,List.mem_map.mpr ⟨(z,ps),b,rfl⟩⟩,g⟩
  rintro ⟨ps,m,g⟩
  obtain ⟨x,a,h⟩ := (bindMem ..).mp m
  obtain ⟨⟨v,l⟩,b,e⟩ := List.mem_map.mp h
  cases e
  exact ⟨a,ok.2 _ a,_,b,g⟩

def together [DecidableEq K] (rs : List (Row Y K)) (a b : Branch Y K) :=
  agrees (background rs ++ a.requires ++ b.requires)

theorem joint [DecidableEq K] (rs : List (Row Y K)) (a b : Branch Y K) :
    together rs a b = true ↔
      ∃ f, valid rs f ∧ fits f a.requires ∧ fits f b.requires := by
  simp only [together,consistent,append,dataExact,and_assoc]

end Obligations.Audit.BookSharedSources
