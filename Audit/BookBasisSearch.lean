import Audit.BookBasisKeys
namespace Obligations.Audit.BookBasis
open Consistency Composition Paragraphs ParagraphFields RegistryIdentity BookReadings
set_option maxHeartbeats 1600000
set_option maxRecDepth 8192
variable {K : Type} {V : K → Type}

def combineRows (xs : List (Report K V)) (fallback : Outcome K V) : Outcome K V :=
  fun k => xs.foldr (fun f y => (f k).getD y) (fallback k)

theorem merged (xs : List (Report K V)) (fallback : Outcome K V) (ok : coherent xs) :
    ∀ f ∈ xs, extendsReport (combineRows xs fallback) f := by
  induction xs with
  | nil => simp
  | cons g xs ih =>
    intro f m k v e
    change (g k).getD (combineRows xs fallback k) = v
    cases t : g k with
    | some u =>
      exact Classical.byContradiction fun ne => ok g (.head _) f m k ⟨u,v,t,e,ne⟩
    | none =>
      rcases List.mem_cons.mp m with rfl|b
      · rw [e] at t
        contradiction
      exact ih (fun x mx y my => ok x (.tail _ mx) y (.tail _ my)) f b k v e

theorem noClash (o : Outcome K V) (xs : List (Report K V))
    (ok : ∀ f ∈ xs, extendsReport o f) : coherent xs := by
  rintro f m g n k ⟨x,y,a,b,ne⟩
  exact ne ((ok f m k x a).symm.trans (ok g n k y b))

variable [∀ k, DecidableEq (V k)]
def search (ks : List K) : List (List (Report K V)) → List (List (Report K V))
  | [] => [[]]
  | row :: rest =>
    (search ks rest).bind fun xs =>
      (row.filter fun f => check ks (f::xs)).map fun f => f::xs

theorem sound (ks : List K) (pool : List (Report K V)) (enough : detects pool ks)
    (rows : List (List (Report K V))) (sub : ∀ row ∈ rows, ∀ f ∈ row, f ∈ pool)
    (xs : List (Report K V)) (yes : xs ∈ search ks rows) :
    (∀ row ∈ rows, ∃ f ∈ row, f ∈ xs) ∧ (∀ f ∈ xs, f ∈ pool) ∧ coherent xs := by
  induction rows generalizing xs with
  | nil =>
    simp [search] at yes
    subst xs
    simp [coherent]
  | cons row rest ih =>
    rw [search] at yes
    obtain ⟨ys,m,g⟩ := BookJointChoice.bind_mem.mp yes
    obtain ⟨f,w,rfl⟩ := List.mem_map.mp g
    obtain ⟨b,t⟩ := List.mem_filter.mp w
    obtain ⟨each,old,_⟩ := ih (fun z e => sub z (.tail _ e)) ys m
    have incl : ∀ x ∈ f :: ys, x ∈ pool := by
      intro x hx
      rcases List.mem_cons.mp hx with rfl|h
      · exact sub row (.head _) _ b
      exact old x h
    refine ⟨?_,incl,(checked ks _ pool enough incl).mp t⟩
    intro z hz
    rcases List.mem_cons.mp hz with rfl|h
    · exact ⟨f,b,.head _⟩
    obtain ⟨u,hu,hit⟩ := each z h
    exact ⟨u,hu,.tail _ hit⟩

theorem complete (ks : List K) (rows : List (List (Report K V))) (o : Outcome K V)
    (ok : ∀ row ∈ rows, ∃ f ∈ row, extendsReport o f) :
    ∃ xs ∈ search ks rows, ∀ f ∈ xs, extendsReport o f := by
  induction rows with
  | nil => exact ⟨[],.head _,by simp⟩
  | cons row rest ih =>
    obtain ⟨xs,m,h⟩ := ih (fun z b => ok z (.tail _ b))
    obtain ⟨f,b,t⟩ := ok row (.head _)
    have all : ∀ g ∈ f :: xs, extendsReport o g := by
      intro g u
      rcases List.mem_cons.mp u with rfl|v
      · exact t
      exact h g v
    have pass : check ks (f::xs) = true := by
      simp only [check,List.all_eq_true,compareAt]
      exact fun x mx y my k _ => noClash o _ all x mx y my k
    exact ⟨_,BookJointChoice.bind_mem.mpr ⟨xs,m,List.mem_map.mpr
      ⟨f,List.mem_filter.mpr ⟨b,pass⟩,rfl⟩⟩,all⟩

end Obligations.Audit.BookBasis
