import Audit.RegistryViewRepair
import Audit.SettlementRejected
import Audit.SettlementSearchTests

namespace Obligations.Audit.SettlementViews
open Consistency Composition LocalVariants RegistryViews RegistrySearch SettlementPaths SettlementExtension
variable (b : Basis) (paid : Nat) (a : Date) (start finish : Option Nat)

def remaining (value : Option Nat) := value.map (· - paid)

def app (_ : Unit) : Use Unit Unit (Bool × Bool) (fun _ => Option Nat) :=
  ⟨b.number,b.args,fun _ => True,atCut b,fun x p =>
    match p with
    | (false,false) => some (b.value x)
    | (true,true) => some (remaining paid (b.value x))
    | _ => none⟩

instance active (g : Unit) : Decidable ((app b paid g).applies a) := isTrue trivial

def seed (_ : Unit) : Evidence (app b paid ()) a :=
  fun _ h => False.elim (Bool.noConfusion (b.variableResult.symm.trans h))

theorem valid (ok : Valid b a) (g) : validUse (app b paid g) a := by
  intro _
  refine ⟨ok.2,?_⟩
  intro x y w v eq
  have sameValue := (SettlementPaths.valid b 0 0 a ok .basis trivial).2 x y w v eq
  have val : b.value x = b.value y := Option.some.inj (congrFun sameValue .opening)
  funext p
  rcases p with ⟨i,k⟩
  cases i <;> cases k <;> simp [app,val]

def target (k : Bool) := if k then finish else start

def flags := [false,true]

def errors := failures (V := fun _ => Option Nat) (app b paid) a (seed b paid a)
  [()] flags flags (target start finish)

theorem errors_iff (ok : Valid b a) :
    () ∈ errors b paid a start finish ↔
      ¬ (start ∈ totals b a ∧ finish = remaining paid start) := by
  have eq := failure_iff (V := fun _ => Option Nat) (app b paid) a (seed b paid a)
    [()] flags flags (by intro g; cases g; decide) (by intro i; cases i <;> decide)
    (by intro k; cases k <;> decide) (valid b paid a ok) (target start finish) ()
  have need := (needed b.number).mpr b.variableResult
  rw [errors,eq,and_iff_right (show (app b paid ()).number ∈ needs from need),
    totals_iff b a ok start]
  apply not_congr
  constructor
  · intro h
    obtain ⟨x,w,read⟩ := h trivial
    have left : start = b.value x := read (false,false) _ rfl
    have right : finish = remaining paid (b.value x) := read (true,true) _ rfl
    exact ⟨⟨x,w,left.symm⟩,by rw [left]; exact right⟩
  rintro ⟨⟨x,w,rfl⟩,rfl⟩ _
  refine ⟨x,w,?_⟩
  rintro ⟨i,k⟩ v hit
  cases i <;> cases k <;> first | contradiction | exact Option.some.inj hit

end Obligations.Audit.SettlementViews
