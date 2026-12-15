import Audit.BookFullScope

/- Искусственная проверка на несовместимость двух заданных проекций.
Вторая запись задаёт контрольное число, а не правовой вывод из книги. -/
namespace Obligations.Audit.BookProfileTests
open Consistency Composition Paragraphs RegistryIdentity BookReadings LocalVariants
open AccordDischargeConsistency (Stage)

def refs (i : Bool) : Reference Unit Unit :=
  ⟨if i then ⟨.termination,2⟩ else ⟨.termination,0⟩,(),(),⟨4,0⟩,⟨6,0⟩⟩

theorem num (s : Slot refs) : number refs s = ⟨.termination,0⟩ := by
  obtain ⟨k,i,h⟩ := s
  subst k
  cases i <;> rfl

structure Setup (p : Paragraph) where
  args : (entry p).schema.Parameters
  facts : Bool → (instanceAt p args).History

def setup (s : Slot refs) : Setup (number refs s) :=
  (num s).symm ▸ (⟨PUnit.unit,id⟩ : Setup ⟨.termination,0⟩)

def control (v : Stage → Accord.OriginalPosition) :=
  if (v .receipt).remaining = 0 then 3 else 1

def demand (v : Stage → Accord.OriginalPosition) := (v .beforeReceipt).demandablePastDue.certain

def plan : Plan refs Bool Unit (fun _ => Nat) where
  args s := (setup s).args
  facts s := (setup s).facts
  terms _ _ := ⟨none,.prohibited⟩
  active _ _ := true
  write i := by
    cases i
    · exact fun v _ => some (demand v)
    · exact fun v _ => some (control v)

def input (b : Bool) : Assessment Bool Unit := ⟨b,⟨4,0⟩,⟨6,0⟩,()⟩
def scope (_ : Assessment Bool Unit) := True

theorem valid (b : Bool) (r : Profile) : validAt refs plan (input b) r := by
  intro i on
  cases i <;> refine ⟨⟨rfl,rfl⟩,?_⟩ <;> intro x y _ _ eq <;> change x = y at eq <;> rw [eq]

abbrev Local (b : Bool) (r : Profile) :=
  Witness AccordDischargeConsistency.model
    ⟨b,⟨4,0⟩,⟨6,0⟩,if r.deferred then .deferred else .sarbash⟩

theorem compare (b : Bool) (r : Profile) (x) (w : Local b r x) :
    demand x = control x ↔ r.deferred = b := by
  unfold demand control
  rw [w.1 .beforeReceipt,w.1 .receipt]
  cases b <;> cases h : r.deferred <;> simp [h] <;> decide

def possible (b : Bool) (r : Profile) :=
  ∃ out, Witness (registry refs plan (domain scope r)) (assess (input b) r) out

theorem possible_iff (b : Bool) (r : Profile) : possible b r ↔ r.deferred = b := by
  unfold possible registry
  rw [IdentityCompact.whole]
  constructor
  · rintro ⟨o,x,h⟩
    obtain ⟨u,e,w,p⟩ := h false trivial rfl
    obtain ⟨v,f,_,q⟩ := h true trivial rfl
    have same : u = v := Option.some.inj (e.symm.trans f)
    have l : o () = demand u := p () _ rfl
    have z : o () = control v := q () _ rfl
    rw [← same] at z
    exact (compare b r u w).mp (l.symm.trans z)
  · intro eq
    obtain ⟨v,w⟩ := AccordDischargeConsistency.accord_realizable
      ⟨b,⟨4,0⟩,⟨6,0⟩,if r.deferred then .deferred else .sarbash⟩ ⟨rfl,rfl⟩
    have e := (compare b r v w).mpr eq
    have one (s : Slot refs) : index refs false = s := by
      obtain ⟨k,i,h⟩ := s
      subst k
      cases i <;> rfl
    let x : ∀ s, Option (Answer refs (data refs plan) s) :=
      fun s => (one s) ▸ (some v : Option (Answer refs (data refs plan) (index refs false)))
    refine ⟨fun _ => demand v,x,?_⟩
    intro i _ _
    cases i
    · exact ⟨v,rfl,w,fun _ _ h => Option.some.inj h⟩
    · exact ⟨v,rfl,w,fun _ _ h => e.trans (Option.some.inj h)⟩

end Obligations.Audit.BookProfileTests
