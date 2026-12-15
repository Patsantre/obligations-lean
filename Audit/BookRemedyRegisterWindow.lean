import Audit.BookRemedyRegisterArchive
namespace Obligations.Audit.BookRemedyRegister
open BookRemedies
variable (pre mid post : Mail)

def outcomes : List (Option Goods) :=
  match first remedies pre with
  | some item => [some item]
  | none =>
    match first remedies mid with
    | none => [first remedies post]
    | some _ => (mid.filter fun n => decide (eligible remedies n)).map fun n => some n.item

theorem silent (ys : Mail) (h : Reorder mid ys) :
    first remedies mid = none ↔ first remedies ys = none := by
  rw [absent,absent]
  exact ⟨fun f n hn => f n ((same_items h n).mpr hn),
    fun f n hn => f n ((same_items h n).mp hn)⟩

theorem options (g : Option Goods) :
    g ∈ outcomes pre mid post ↔
      ∃ ys, Reorder mid ys ∧ g = required .defective (pre ++ ys ++ post) := by
  simp only [required,List.append_assoc,BookRemedies.append]
  unfold outcomes
  cases first remedies pre with
  | some item =>
    simp only [List.mem_cons,List.not_mem_nil,or_false,prefer]
    exact ⟨fun h => ⟨mid,.keep _,h⟩,fun ⟨_,_,h⟩ => h⟩
  | none =>
    simp only [prefer]
    cases z : first remedies mid with
    | none =>
      simp only [List.mem_cons,List.not_mem_nil,or_false]
      constructor
      · intro h
        exact ⟨mid,.keep _,by rw [z]; exact h⟩
      rintro ⟨ys,p,h⟩
      rw [(silent mid ys p).mp z] at h
      exact h
    | some item =>
      simp only [List.mem_map,List.mem_filter,decide_eq_true_eq]
      constructor
      · rintro ⟨n,⟨m,a⟩,rfl⟩
        obtain ⟨ys,r,k⟩ := (reachable_exact remedies mid n.item).mpr ⟨n,m,a,rfl⟩
        exact ⟨ys,r,by rw [k]⟩
      rintro ⟨ys,p,h⟩
      cases k : first remedies ys with
      | none =>
        have bad := (silent mid ys p).mpr k
        rw [z] at bad
        contradiction
      | some x =>
        obtain ⟨n,m,a,b⟩ := (reachable_exact remedies mid x).mp ⟨ys,p,k⟩
        rw [k] at h
        exact ⟨n,⟨m,a⟩,by rw [b];exact h.symm⟩

theorem inhabited : required .defective (pre ++ mid ++ post) ∈ outcomes pre mid post :=
  (options ..).mpr ⟨mid,.keep _,rfl⟩

theorem uncertain :
    (∃ g ∈ outcomes pre mid post, ∃ h ∈ outcomes pre mid post, g ≠ h) ↔
    first remedies pre = none ∧ ∃ n ∈ mid, ∃ m ∈ mid, eligible remedies n ∧
      eligible remedies m ∧ n.item ≠ m.item := by
  rw [← gap_exact]
  simp only [options,required,List.append_assoc,BookRemedies.append]
  constructor
  · rintro ⟨_,⟨xs,hx,rfl⟩,_,⟨ys,hy,rfl⟩,ne⟩
    cases e : first remedies pre with
    | some item => simp [e,prefer] at ne
    | none =>
      exact ⟨rfl,xs,ys,hx,hy,fun eq => ne (by rw [eq])⟩
  rintro ⟨e,xs,ys,hx,hy,ne⟩
  refine ⟨_,⟨xs,hx,rfl⟩,_,⟨ys,hy,rfl⟩,?_⟩
  rw [e]
  have both := (silent mid xs hx).symm.trans (silent mid ys hy)
  cases l : first remedies xs <;> cases r : first remedies ys <;>
    simp_all [prefer]

end Obligations.Audit.BookRemedyRegister
