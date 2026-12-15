import Audit.BookCoheirJournal
namespace Obligations.Audit.BookCoheir
set_option maxRecDepth 8192
set_option maxHeartbeats 2000000
set_option synthInstance.maxSize 512
open BookApportion BookCoincide
open StatutoryDebt (Holder HeirFact)
open ClaimTransfer.Statutory (Evidence)
open Surety (Moment)


namespace Ledger
variable (l : Ledger)

def openBalance := l.b.debt - units l.rows

def compatible (w : Window) (z : Nat) :=
  allowed l.b w z ∧ l.b.collects z (paid l.rows)

def further (w : Window) (z n : Nat) :=
  l.compatible w z ∧ ∃ y, l.b.collects z (add (paid l.rows) y) ∧
    sum y l.b.others = n ∧ ∀ u, l.b.collects z (add (paid l.rows) u) → sum u l.b.others ≤ n

def interval (w : Window) : Option Window :=
  let high := min w.hi l.openBalance
  if w.lo ≤ high then
    some ⟨l.b.ceiling high - units l.rows,l.b.ceiling w.lo - units l.rows⟩
  else none

end Ledger

variable (f : File) (currency : String) (l : Ledger)
theorem paid_exact (h : f.scan currency = .ok l) (z : Nat) :
    l.b.collects z (paid l.rows) ↔ z + units l.rows ≤ l.b.debt := by
  obtain ⟨read,_,_,⟨costs,_,ok⟩,cap,_⟩ := (File.scan_exact ..).mp h
  obtain ⟨sumEq,off⟩ := booked _ (File.valid _ _ read) _ _ _ ok
  simp only [Budget.collects,sumEq,Budget.residual]
  constructor
  · intro p; have := p.2.2.2; omega
  intro p
  exact ⟨by omega,cap,off,by omega⟩

theorem possible_at (h : f.scan currency = .ok l) (w : Window) (z : Nat) :
    l.compatible w z ↔ w.lo ≤ z ∧ z ≤ min w.hi l.openBalance := by
  have le := ((File.scan_exact ..).mp h).2.2.2.2.2
  rw [Ledger.compatible,paid_exact _ _ _ h]
  unfold allowed Ledger.openBalance
  omega

theorem further_exact (h : f.scan currency = .ok l) (w : Window) (z n : Nat) :
    l.further w z n ↔ w.lo ≤ z ∧ z ≤ min w.hi l.openBalance ∧
      units l.rows + n = l.b.ceiling z := by
  obtain ⟨read,_,_,⟨costs,_,ok⟩,_,_⟩ := (File.scan_exact ..).mp h
  have valid := File.valid _ _ read
  have eq := (booked _ valid _ _ _ ok).1
  rw [Ledger.further,← and_assoc,← possible_at _ _ _ h]
  apply and_congr_right
  intro c
  have cap := remaining _ _ _ valid c.2
  rw [eq] at cap
  have next := after_valid _ _ _ valid c.2
  obtain ⟨y,k,t⟩ := (realizable _ next 0 _ (Nat.zero_le _)).mpr (Nat.le_refl _)
  change sum y l.b.others = _ at t
  constructor
  · rintro ⟨x,xok,rfl,maximal⟩
    have up := (limits _ next _ _ ((sequence _ _ _ c.2 x).mpr xok)).2.1
    change sum x l.b.others ≤ _ at up
    have low := maximal _ ((sequence _ _ _ c.2 y).mp k)
    omega
  intro e
  refine ⟨y,(sequence _ _ _ c.2 y).mp k,by omega,?_⟩
  intro x xok
  have up := (limits _ next _ _ ((sequence _ _ _ c.2 x).mpr xok)).2.1
  change sum x l.b.others ≤ _ at up
  omega

theorem interval_exact (h : f.scan currency = .ok l) (w : Window) (n : Nat) :
    (∃ z, l.further w z n) ↔ ∃ r, l.interval w = some r ∧ r.lo ≤ n ∧ n ≤ r.hi := by
  obtain ⟨read,_,_,⟨costs,_,ok⟩,_,le⟩ := (File.scan_exact ..).mp h
  have valid := File.valid _ _ read
  have eq := (booked _ valid _ _ _ ok).1
  have up := (limits _ valid 0 _ ((paid_exact _ _ _ h 0).mpr (by omega))).2.1
  rw [eq] at up
  simp only [further_exact _ _ _ h,Ledger.interval]
  split
  · unfold Ledger.openBalance Budget.ceiling Budget.residual at *
    constructor
    · rintro ⟨z,lz,hz,e⟩
      exact ⟨_,rfl,by dsimp only; omega,by dsimp only; omega⟩
    rintro ⟨r,e,lr,hr⟩
    cases e
    dsimp only at lr hr
    exact ⟨min w.hi (l.b.debt - units l.rows - n),by omega,by omega,by omega⟩
  constructor
  · rintro ⟨z,hz,e,_⟩; omega
  rintro ⟨_,e,_⟩; contradiction

end Obligations.Audit.BookCoheir
