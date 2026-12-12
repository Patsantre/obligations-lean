import Audit.RegistryArchive

namespace Obligations.Audit.RegistryArchiveTests
open Consistency Composition DocumentArchive RegistryArchive LocalVariants SuretyConsistency
open Surety (Moment)

abbrev File := List (Line Unit)
abbrev Case := Assessment File Unit
def dates : Bool → Moment
  | false => ⟨7,0⟩
  | true => ⟨8,0⟩

/-- Проверка двух оценок одного ранее предъявленного объёма.
По условию примера каждая справка устанавливает отдельную часть,
и при каждой оценке остаётся неопределённость ещё в три единицы. -/
def bounds (xs : File) : FilingBounds :=
  let lo := SettlementDocuments.sumCash (receipts xs |>.map SettlementSeries.Receipt.cash)
  ⟨9,lo,lo+3,0⟩

def uses (_ : Bool) : Use File Unit Unit (fun _ => Nat) :=
  ⟨⟨.security,11⟩,PUnit.unit,fun _ => True,
    fun a => ⟨bounds a.history,a.cut,a.knownThrough,()⟩,fun x _ => some x⟩

instance active (a : Case) (i : Bool) : Decidable ((dated uses dates i).applies a) :=
  inferInstanceAs (Decidable (a.cut.before (dates i) = false ∧ True))

def input (a : Case) : ∀ i, RegistrySearch.Evidence (dated uses dates i) a := by
  intro i _ h
  have f : fixed ⟨.security,11⟩ = false := rfl
  exact False.elim (Bool.noConfusion (f.symm.trans h))

theorem ready (a : Case) : Ready uses dates a := by
  intro i _ _
  constructor
  · exact Nat.le_add_right _ 3
  · intro x y _ _ h
    change x = y at h
    rw [h]

def run (a : Case) := solve [] uses dates a [false,true] [()] (input a)

theorem exact (a : Case) :
    (run a).isSome = true ↔ Clean [] a ∧
      ∃ o, ∀ t, a.cut.before t = false → Common uses dates a o t :=
  found [] uses dates a _ _ (input a) (fun _ => 0)
    (by intro i; cases i <;> decide) (by intro i; cases i; decide) (ready a)

def first : Line Unit := ⟨⟨dates false,()⟩,1,4⟩
def second (qty : Nat) : Line Unit := ⟨⟨dates true,()⟩,2,qty⟩
def file (qty : Nat) : Case := ⟨[second qty,first,first],dates true,dates true,()⟩

theorem limitsAt (a : Case) (o : Unit → Nat) (i : Bool) :
    accepts (uses i) (atDate a (dates i)) o ↔
      let h := bounds (batch a.history (dates i))
      min h.collectible h.lower ≤ o () ∧ o () ≤ min h.collectible (h.upper+h.concurrent) := by
  let t : Assessment FilingBounds Unit :=
    ⟨bounds (batch a.history (dates i)),dates i,a.knownThrough,()⟩
  have eq := VariantEnumeration.filings_iff t (o ())
  rw [VariantEnumeration.filings,VariantEnumeration.interval_iff] at eq
  apply Iff.trans _ eq.symm
  constructor
  · intro test
    obtain ⟨x,w,ext⟩ := test trivial
    have same : o () = x := ext () x rfl
    exact same.symm ▸ w
  · intro w _
    refine ⟨o (),w,?_⟩
    intro k v h
    cases k
    exact Option.some.inj h

theorem clash :
    (∀ i, ∃ o, accepts (uses i) (atDate (file 4) (dates i)) o) ∧
    (run (file 4)).isSome = false ∧ (run (file 3)).isSome = true := by
  constructor
  · intro i
    cases i
    · exact ⟨fun _ => 4,(limitsAt ..).mpr (by decide)⟩
    · exact ⟨fun _ => 8,(limitsAt ..).mpr (by decide)⟩
  constructor
  · rw [← Bool.not_eq_true,exact]
    rintro ⟨_,o,all⟩
    have both := all (dates true) rfl
    have lo : 8 ≤ o () := ((limitsAt ..).mp (both true rfl)).1
    have hi : o () ≤ 7 := ((limitsAt ..).mp (both false rfl)).2
    exact Nat.not_succ_le_self 7 (Nat.le_trans lo hi)
  · apply (exact _).mpr
    refine ⟨⟨rfl,(DocumentArchive.check_iff ..).mp (by decide)⟩,fun _ => 7,?_⟩
    intro t _ i _
    apply (limitsAt ..).mpr
    cases i <;> decide

def result (a : Case) := (run a).map fun out =>
  (out.report (), (out.answers false : Option Nat), (out.answers true : Option Nat))

#eval show IO Unit from do
  unless result (file 3) == some (some 7,some 7,some 7) &&
      (result (file 4)).isNone &&
      (result {file 3 with history := [second 3,second 4,first]}).isNone &&
      (result {file 3 with cut := dates false}).any (fun row => row.2.2.isNone && row.2.1.isSome)
    do throw (IO.userError "Ошибка сверки дат или документов")

end Obligations.Audit.RegistryArchiveTests
