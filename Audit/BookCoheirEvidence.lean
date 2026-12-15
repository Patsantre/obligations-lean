import Audit.BookCoheirFile
namespace Obligations.Audit.BookCoheir
set_option maxRecDepth 8192
set_option maxHeartbeats 2000000
set_option synthInstance.maxSize 512
open BookApportion BookCoincide
open StatutoryDebt (Holder HeirFact)
open ClaimTransfer.Statutory (Evidence)
open Surety (Moment)


theorem filter_keys {X : Type} (xs : List X) (key : X → String) (p : X → Bool)
    (h : distinct (xs.map key)) : distinct ((xs.filter p).map key) := by
  induction xs with
  | nil => trivial
  | cons x xs ih =>
    have tail := ih h.2
    by_cases hit : p x = true
    · simp only [List.filter,hit,if_true,List.map]
      refine ⟨?_,tail⟩
      intro bad
      obtain ⟨y,m,e⟩ := List.mem_map.mp bad
      exact h.1 (List.mem_map.mpr ⟨y,(List.mem_filter.mp m).1,e⟩)
    simpa [hit] using tail

theorem found (xs : List (HeirFact String)) (i : String)
    (h : i ∈ xs.map HeirFact.person) :
    ∃ x ∈ xs, x.person = i ∧ (xs.find? fun k => decide (k.person = i)) = some x := by
  induction xs with
  | nil => cases h
  | cons y ys ih =>
    by_cases e : y.person = i
    · exact ⟨y,.head _,e,by simp [List.find?,e]⟩
    have tail := (List.mem_cons.mp h).resolve_left (Ne.symm e)
    obtain ⟨x,m,k,eq⟩ := ih tail
    exact ⟨x,.tail _ m,k,by simp [List.find?,e,eq]⟩

namespace File
variable (f : File) (b : Budget)

theorem valid (h : f.read = .ok b) : b.valid := by
  obtain ⟨n,rows,_,_,s,rfl⟩ := (read_exact ..).mp h
  obtain ⟨_,_,_,_,keys,_,mem,_,_,_,cost⟩ := s
  have dis : distinct f.people := filter_keys f.persons HeirFact.person _ keys
  have ds := filter_keys f.people id (fun i => decide (i ≠ f.creditor)) (by simpa using dis)
  change distinct f.others ∧ f.creditor ∉ f.others ∧
    ∀ i ∈ f.creditor :: f.others, used rows i ≤ f.value i
  refine ⟨by simpa [others] using ds,by intro m; have := (List.mem_filter.mp m).2; simp at this,?_⟩
  intro i t
  apply cost
  cases t with
  | head => exact mem
  | tail _ m => exact (List.mem_filter.mp m).1

theorem origin (h : f.read = .ok b) (i : String) (m : i ∈ b.creditor :: b.others) :
    ∃ stamp, (⟨i,.decided true stamp,some (b.value i)⟩ : HeirFact String) ∈ f.persons ∧
      stamp.before f.event.when = false ∧ f.known.before stamp = false := by
  obtain ⟨n,rows,_,_,s,rfl⟩ := (read_exact ..).mp h
  obtain ⟨_,_,_,known,_,_,mem,_,all,_⟩ := s
  have hit : i ∈ f.people := by
    cases m with
    | head => exact mem
    | tail _ z => exact (List.mem_filter.mp z).1
  obtain ⟨⟨who,e,v⟩,a,eq,loc⟩ := found f.accepted i hit
  change who = i at eq
  subst who
  have present := all _ a
  obtain ⟨original,yes⟩ := List.mem_filter.mp a
  have k := known _ original
  change decide (e.atTime f.known = some true) = true at yes
  cases e with
  | pending => contradiction
  | decided accepted stamp =>
    cases accepted
    · cases e : f.known.before stamp <;> simp [Evidence.atTime,e] at yes
    simp [knownFact] at k
    cases v with
    | none => contradiction
    | some val =>
      refine ⟨stamp,?_,k.2,k.1⟩
      simpa [budget,value,loc] using original

end File

end Obligations.Audit.BookCoheir
