import Audit.RegistryQueries

namespace Obligations.Audit.RegistryExtension
open Consistency Composition LocalVariants ParagraphFields RegistrySearch
variable {H R K I J : Type} {V : K → Type}
variable (old : I → Use H R K V) (added : J → Use H R K V)
variable (domain : Assessment H R → Prop) (a : Assessment H R)
variable (prior : RegistryModel.Result old)

def union : Sum I J → Use H R K V
  | .inl i => old i
  | .inr j => added j

def record (i : I) : Report K V :=
  match prior.2 i with
  | none => fun _ => none
  | some x => (old i).encode x

def preserves (full : RegistryModel.Result (union old added)) :=
  ∀ i, full.2 (.inl i) = prior.2 i

def extendible :=
  ∃ full, Witness (RegistryModel.model (union old added) domain) a full ∧
    preserves old added prior full

theorem recorded (w : Witness (RegistryModel.model old domain) a prior) (i : I) :
    extendsReport prior.1 (record old prior i) := by
  by_cases on : (old i).applies a
  · obtain ⟨x,hit,_,ext⟩ := RegistryModel.projection _ _ _ _ w i on
    rwa [record,hit]
  simp [record,(w.1 i).2 on,extendsReport]

theorem sameLocal (w : Witness (RegistryModel.model old domain) a prior) (o : Outcome K V) :
    Witness (RegistryModel.model old domain) a (o,prior.2) ↔
      ∀ i, extendsReport o (record old prior i) := by
  constructor
  · intro h i
    exact recorded old domain a (o,prior.2) h i
  intro fits
  constructor
  · intro i
    refine ⟨fun on => ?_,(w.1 i).2⟩
    obtain ⟨x,hit,possible,_⟩ := (w.1 i).1 on
    have ext := fits i
    rw [record,hit] at ext
    exact ⟨x,hit,possible,ext⟩
  rintro _ _ _ ⟨i,n,c,f,rfl,rfl,on,d,rfl⟩
  exact w.2 ⟨i,n⟩ ⟨i,c⟩ _ ⟨i,n,c,f,rfl,rfl,on,d,rfl⟩

theorem combine (o : Outcome K V)
    (x : ∀ i, Option (RegistryModel.source old i).Outcome)
    (y : ∀ j, Option (RegistryModel.source added j).Outcome)
    (l : Witness (RegistryModel.model old domain) a (o,x))
    (r : Witness (RegistryModel.model added domain) a (o,y)) :
    ∃ full, Witness (RegistryModel.model (union old added) domain) a full ∧
      full.1 = o ∧ (∀ i, full.2 (.inl i) = x i) ∧ (∀ j, full.2 (.inr j) = y j) := by
  let both : ∀ t, Option (RegistryModel.source (union old added) t).Outcome
    | .inl i => x i
    | .inr j => y j
  refine ⟨(o,both),⟨?_,?_⟩,rfl,fun _ => rfl,fun _ => rfl⟩
  · rintro (i|j)
    · exact l.1 i
    exact r.1 j
  rintro _ _ _ ⟨t,n,c,f,rfl,rfl,on,d,rfl⟩
  cases t with
  | inl i => exact l.2 ⟨i,n⟩ ⟨i,c⟩ _ ⟨i,n,c,f,rfl,rfl,on,d,rfl⟩
  | inr j => exact r.2 ⟨j,n⟩ ⟨j,c⟩ _ ⟨j,n,c,f,rfl,rfl,on,d,rfl⟩

theorem exact (w : Witness (RegistryModel.model old domain) a prior) :
    extendible old added domain a prior ↔ ∃ o,
      (∀ i, extendsReport o (record old prior i)) ∧ ∀ j, accepts (added j) a o := by
  constructor
  · rintro ⟨full,ok,same⟩
    refine ⟨full.1,fun i => ?_,fun j active => ?_⟩
    · have h := recorded (union old added) domain a full ok (.inl i)
      unfold record at h
      rw [same i] at h
      unfold record; cases e : prior.2 i <;> rw [e] at h <;> exact h
    obtain ⟨x,_,localOk,ext⟩ := RegistryModel.projection _ _ _ _ ok (.inr j) active
    exact ⟨x,localOk,ext⟩
  rintro ⟨o,fits,all⟩
  obtain ⟨y,r⟩ := (RegistryModel.witness_iff added domain a o).mpr all
  obtain ⟨full,h,_,l,_⟩ := combine old added domain a o prior.2 y
    ((sameLocal old domain a prior w o).mpr fits) r
  exact ⟨full,h,l⟩

end Obligations.Audit.RegistryExtension
