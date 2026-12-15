import Audit.AssignedGrowth

namespace Obligations.Audit.JournalDelta
open Setoff PortionPartitionConsistency CoverageMultiplicity BookGrowth
open Subsidiary (Portion)
variable {P : Type}

def journal (ledger : Result P) (id : String) :=
  (ledger.entries.filter (·.declaration == id)).map Match.passivePart

def beyond (face : Nat) : List Portion → Nat
  | [] => 0
  | x :: xs => (x.hi - max face x.lo) + beyond face xs

def hit (xs : List Portion) (u : Nat) := xs.any (·.has u)

def tally (face : Nat) (test : Nat → Bool) :=
  unitSum (fun u => if test u then 1 else 0) 0 face

variable (face : Nat) (old final entries : List Portion)

def priorOverlap := tally face (fun u => hit entries u && hit old u)
def absent := tally face (fun u => hit entries u && !hit old u && !hit final u)
def other := tally face (fun u => hit final u && !hit old u && !hit entries u)
def loss := beyond face entries + excess face entries + priorOverlap face old entries +
  absent face old final entries

theorem faceSum (ms : List Match) (n : Nat) :
    ms.foldl (fun a m => a + m.units) n = n + gross face (ms.map Match.passivePart) +
      beyond face (ms.map Match.passivePart) := by
  induction ms generalizing n with
  | nil => simp [gross,beyond]
  | cons m ms ih =>
    rw [List.foldl,ih,List.map,gross,beyond]
    simp only [Match.passivePart]
    omega

theorem posted (ledger : Result P) (id : String) :
    ledger.applied id = net face (journal ledger id) + excess face (journal ledger id) +
      beyond face (journal ledger id) := by
  unfold journal Result.applied
  rw [faceSum face,Nat.zero_add,gross_eq]

theorem difference :
    added face old final + priorOverlap face old entries + absent face old final entries =
      net face entries + other face old final entries := by
  simp only [added,priorOverlap,absent,other,tally,hit,net,covered_exact,Nat.sub_zero]
  induction face with
  | zero => rfl
  | succ n ih =>
    simp only [unitSum,Nat.zero_add]
    cases old.any (·.has n) <;> cases final.any (·.has n) <;> cases entries.any (·.has n) <;>
      simp only [Bool.not_true,Bool.not_false,Bool.and_true,Bool.and_false,if_true,
        Bool.false_eq_true,if_false] <;> omega

theorem delta (ledger : Result P) (id : String) :
    added face old final + loss face old final (journal ledger id) =
      ledger.applied id + other face old final (journal ledger id) := by
  have eq := difference face old final (journal ledger id)
  rw [posted face ledger id]
  unfold loss
  omega

theorem tallyZero (test : Nat → Bool) :
    tally face test = 0 ↔ ∀ u, u < face → test u = false := by
  induction face with
  | zero => simp [tally,unitSum,Nat.not_lt_zero]
  | succ n ih =>
    have step : tally (n+1) test = tally n test + (if test n then 1 else 0) := by
      simp [tally,unitSum]
    rw [step]
    constructor
    · intro eq u lt
      by_cases last : u = n
      · subst u; cases h : test n <;> simp [h] at eq ⊢
      exact ih.mp (by omega) u (by omega)
    intro all
    rw [ih.mpr (fun u h => all u (by omega)),all n (by omega)]
    rfl

private theorem addZero (x y : Nat) : x + y = 0 ↔ x = 0 ∧ y = 0 := by omega

theorem beyondZero :
    beyond face entries = 0 ↔ ∀ p ∈ entries, p.lo < p.hi → p.hi ≤ face := by
  induction entries with
  | nil => simp [beyond]
  | cons p ps ih =>
    rw [beyond,addZero,ih]
    simp only [List.mem_cons]
    constructor
    · rintro ⟨le,rest⟩ q (rfl | m) lt
      · omega
      exact rest q m lt
    intro all
    have le := all p (.inl rfl)
    exact ⟨by omega,fun q m => all q (.inr m)⟩

theorem lossZero :
    loss face old final entries = 0 ↔
      (∀ p ∈ entries, p.lo < p.hi → p.hi ≤ face) ∧ Once face entries ∧
      ∀ u, u < face → hit entries u = true → hit old u = false ∧ hit final u = true := by
  have duplicate : excess face entries = 0 ↔ Once face entries := by
    rw [once_iff]
    have eq := gross_eq face entries
    omega
  simp only [loss,addZero,beyondZero,duplicate,priorOverlap,absent,tallyZero]
  constructor
  · rintro ⟨⟨⟨bounds,once⟩,prior⟩,seen⟩
    refine ⟨bounds,once,?_⟩
    intro u lt h
    have p := prior u lt
    have f := seen u lt
    simp [h] at p
    simp [h,p] at f
    exact ⟨p,f⟩
  rintro ⟨bounds,once,valid⟩
  refine ⟨⟨⟨bounds,once⟩,?_⟩,?_⟩ <;> intro u lt <;> cases h : hit entries u
  all_goals first | rfl | simp [valid u lt h]

theorem otherZero :
    other face old final entries = 0 ↔
      ∀ u, u < face → hit final u = true → hit old u = true ∨ hit entries u = true := by
  rw [other,tallyZero]
  constructor
  · intro h u lt yes
    have eq := h u lt
    cases a : hit old u <;> simp [yes,a] at eq ⊢
    exact eq
  intro h u lt
  cases e : hit final u
  · rfl
  rcases h u lt e with a | a <;> simp [a]

end Obligations.Audit.JournalDelta
