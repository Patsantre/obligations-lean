import Audit.RegistryConservative
import Audit.SettlementPaths

namespace Obligations.Audit.SettlementExtension
open Consistency Composition ParagraphFields Paragraphs SettlementPaths LocalVariants
variable (b : Basis) (debt cash : Nat) (a : Date)

def old (_ : Unit) := uses b debt cash .basis
def post : Bool → App
  | false => uses b debt cash .distribution
  | true => uses b debt cash .discharge

instance activeOld (i : Unit) : Decidable ((old b debt cash i).applies a) := isTrue trivial
instance activeNew (i : Bool) : Decidable ((post b debt cash i).applies a) := by
  cases i <;> exact isTrue trivial

def extra (clock : a.knownThrough.before a.cut = false) :
    ∀ j, RegistrySearch.Evidence (post b debt cash j) a
  | false => seed b debt cash a clock .distribution
  | true => seed b debt cash a clock .discharge

def allIds : List (Sum Unit Bool) := [.inl (),.inr false,.inr true]

def scan (clock : a.knownThrough.before a.cut = false) :=
  RegistryBranches.counterexample (old b debt cash) (post b debt cash) a
    (fun _ => seed b debt cash a clock .basis) (extra b debt cash a clock)
    [()] allIds keys (fun _ => none)

def stable := ∀ prev, Witness (RegistryModel.model (old b debt cash) (Valid b)) a prev →
    RegistryExtension.extendible (old b debt cash) (post b debt cash) (Valid b) a prev

theorem scan_iff (ok : Valid b a) : scan b debt cash a ok.1 = none ↔ stable b debt cash a := by
  apply RegistryBranches.exact
  · intro i; cases i; decide
  · rintro (u|i)
    · cases u; exact .head _
    cases i
    · exact .tail _ (.head _)
    exact .tail _ (.tail _ (.head _))
  · intro k; cases k <;> decide
  · intro _; exact valid b debt cash a ok .basis
  intro i
  cases i
  · exact valid b debt cash a ok .distribution
  exact valid b debt cash a ok .discharge

theorem criterion (ok : Valid b a) :
    scan b debt cash a ok.1 = none ↔
      ∀ x, Witness (instanceAt b.number b.args).model (atCut b a) x → b.value x = some debt := by
  rw [scan_iff b debt cash a ok]
  constructor
  · intro all x w
    let o : Ledger := fun _ => b.value x
    have accepted (i : Unit) : accepts (old b debt cash i) a o := by
      intro _
      refine ⟨x,w,?_⟩
      intro k v h
      change openLine (b.value x) k = some v at h
      cases k <;> first | contradiction | exact Option.some.inj h
    obtain ⟨locals,prior⟩ := (RegistryModel.witness_iff _ (Valid b) a o).mpr accepted
    have ext := all _ prior
    obtain ⟨z,kept,rest⟩ := (RegistryExtension.exact _ _ _ _ _ prior).mp ext
    obtain ⟨y,hit,_,line⟩ := RegistryModel.projection _ _ _ _ prior () trivial
    have before := kept ()
    rw [RegistryExtension.record,hit] at before
    obtain ⟨u,_,after⟩ := rest false trivial
    exact (line .opening _ rfl).trans ((before .opening _ rfl).symm.trans (after .opening _ rfl))
  intro all prev w
  apply (RegistryExtension.exact _ _ _ _ _ w).mpr
  refine ⟨result debt cash,?_,?_⟩
  · intro i
    obtain ⟨x,hit,good,_⟩ := RegistryModel.projection _ _ _ _ w i trivial
    rw [RegistryExtension.record,hit]
    change extendsReport _ (openLine (b.value x))
    rw [all x good]
    intro k v h
    cases k <;> first | contradiction | exact Option.some.inj h
  intro j _
  cases j
  · refine ⟨_,dist debt cash a ok.1,?_⟩
    intro k v h
    cases k <;> first | contradiction | exact Option.some.inj h
  refine ⟨_,final debt cash a ok.1,?_⟩
  intro k v h
  change discharge cash (settled debt cash) k = some v at h
  cases k <;> simp [discharge,settled,result,Nat.sub_sub_self (Nat.min_le_left cash debt)] at h ⊢ <;> exact h

end Obligations.Audit.SettlementExtension
