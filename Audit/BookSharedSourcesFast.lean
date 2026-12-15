import Audit.BookSharedSourcesPlan
namespace Obligations.Audit.BookSharedSources
open BookPriority BookSourceOrders
set_option maxRecDepth 4096
set_option maxHeartbeats 3000000

variable {Y K : Type} [DecidableEq K]

theorem triangle (x y z : Pins K) : agrees (x ++ y ++ z) = true ↔
    agrees (x ++ y) = true ∧ agrees (x ++ z) = true ∧ agrees (y ++ z) = true := by
  constructor
  · intro h
    obtain ⟨f,v,h⟩ := (consistent ..).mp h
    rw [append,append] at h
    simp only [consistent,append]
    exact ⟨⟨f,v,h.1⟩,⟨f,v,h.1.1,h.2⟩,f,v,h.1.2,h.2⟩
  simp only [agrees,List.all_eq_true,Bool.and_eq_true,decide_eq_true_eq,appendMem]
  rintro ⟨xy,xz,yz⟩ i ((a|b)|c)
  · refine ⟨(xy i (.inl a)).1,?_⟩
    rintro j (d|e)
    · exact (xy i (.inl a)).2 j d
    exact (xz i (.inl a)).2 j (.inr e)
  · refine ⟨(xy i (.inr b)).1,?_⟩
    rintro j (d|e)
    · exact (xy i (.inr b)).2 j d
    exact (yz i (.inl b)).2 j (.inr e)
  refine ⟨(xz i (.inr c)).1,?_⟩
  rintro j ((d|e)|l)
  · exact (xz i (.inr c)).2 j (.inl d)
  · exact (yz i (.inr c)).2 j (.inl e)
  exact (xz i (.inr c)).2 j (.inr l)

variable (rs : List (Row Y K)) (m : Mode) (sig : Y → SuretyConsistency.FilingBounds)

def live := (paths rs).filter fun a => agrees (background rs ++ a.requires)
def linked (a b : Branch Y K) :=
  match m with
  | .after => agrees (a.requires ++ b.requires)
  | .before => true

theorem linkExact (a b : Branch Y K) :
    jointCheck rs m a b = true ↔ agrees (background rs ++ a.requires) = true ∧
      agrees (background rs ++ b.requires) = true ∧ linked m a b = true := by
  cases m with
  | after => exact triangle ..
  | before =>
    simp only [jointCheck,Bool.and_eq_true,joint,linked,consistent,append,dataExact,
      and_self,and_true,and_assoc]

theorem liveExact (a : Branch Y K) :
    a ∈ live rs ↔ a ∈ paths rs ∧ ∃ f, valid rs f ∧ fits f a.requires := by
  simp only [live,List.mem_filter,consistent,append,dataExact,and_assoc]

def bad (a b : Branch Y K) := linked m a b && !compare sig a b

def check := (live rs).all fun a => (live rs).all fun b => !bad m sig a b

theorem optimized : check rs m sig = true ↔ pairs rs m sig = true := by
  simp only [check,pairs,List.all_eq_true,live,List.mem_filter,Bool.or_eq_true,Bool.not_eq_true]
  constructor
  · intro ok a i b j
    cases e : jointCheck rs m a b with
    | false => exact .inl rfl
    | true =>
      obtain ⟨x,y,g⟩ := (linkExact ..).mp e
      have h := ok a ⟨i,x⟩ b ⟨j,y⟩
      exact .inr (by simpa [bad,g] using h)
  rintro h a ⟨i,x⟩ b ⟨j,y⟩
  cases e : linked m a b with
  | false => simp [bad,e]
  | true =>
    have jn := (linkExact ..).mpr ⟨x,y,e⟩
    have yes := (h a i b j).resolve_left (by simp [jn])
    simp [bad,e,yes]

theorem rejection : check rs m sig = false ↔
    ∃ a ∈ live rs, ∃ b ∈ live rs, bad m sig a b = true := by
  rw [← Bool.not_eq_true,check]
  simp only [List.all_eq_true,Bool.not_eq_true]
  constructor
  · intro h
    apply Classical.byContradiction
    intro no
    apply h
    intro a i b j
    cases e : bad m sig a b with
    | true => exact (no ⟨a,i,b,j,e⟩).elim
    | false => rfl
  rintro ⟨a,i,b,j,g⟩ h
  have e := h a i b j
  simp [g] at e

end Obligations.Audit.BookSharedSources
