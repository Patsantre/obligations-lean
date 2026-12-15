import Audit.BookAuthorArchiveDates
namespace Obligations.Audit.BookAuthorArchive
open BookFill BookFill.ChargeTests BookCoercion BookChronology Surety
set_option maxRecDepth 8192
set_option maxHeartbeats 3500000
open BookEffective

abbrev Queries := List (Journal × Nat)
def asks (qs : Queries) (xs : Journal) (n : Nat) := (xs,n) ∈ qs
def key (date : Bool) (xs : Journal) :=
  (docket (record date) endDate (atDay date) (cap date) xs).history
def table (date : Bool) (qs : Queries) := qs.map fun t => (key date t.1,t.2)

theorem table_exact (date : Bool) (qs : Queries) :
    check (table date qs) = true ↔
    demands (record date) endDate (atDay date) (cap date) (asks qs) := by
  let row := fun t : Journal × Nat => (key date t.1,t.2)
  constructor
  · intro h
    have read (xs n) (hx : asks qs xs n) :
        legal (key date xs) n ∧ assign (table date qs) (key date xs) = n :=
      (check_iff _).mp h (row (xs,n)) (List.mem_map_of_mem row hx)
    refine ⟨fun xs n hx => (read xs n hx).1,?_⟩
    intro xs n ys m hx hy e
    exact (read xs n hx).2.symm.trans
      ((congrArg (assign (table date qs)) e).trans (read ys m hy).2)
  rintro ⟨legalAll,same⟩
  apply (check_iff _).mpr
  intro t ht
  obtain ⟨⟨xs,n⟩,hx,rfl⟩ := List.mem_map.mp ht
  refine ⟨legalAll xs n hx,?_⟩
  letI dec : ∀ d, Decidable (∃ t ∈ qs, key date t.1 = d) := fun _ => Classical.propDecidable _
  let f := fun d => if h : ∃ t ∈ qs, key date t.1 = d then h.choose.2 else 0
  apply recover _ f
  · intro u hu
    obtain ⟨⟨ys,m⟩,hy,rfl⟩ := List.mem_map.mp hu
    have e : ∃ t ∈ qs, key date t.1 = key date ys := ⟨(ys,m),hy,rfl⟩
    change f (key date ys) = m
    dsimp only [f]
    rw [dif_pos e]
    exact same _ _ ys m e.choose_spec.1 hy e.choose_spec.2
  exact List.mem_map_of_mem row hx

def run (mode : Reading) (date : Bool) (delta : Int) (court : Nat) (qs : Queries) :=
  BookBankGap.passes BookBankGap.actual delta &&
    (decide (court = fee mode) && check (table date qs))

theorem run_exact (mode : Reading) (date : Bool) (delta : Int) (court : Nat) (qs : Queries) :
    run mode date delta court qs = true ↔ dated mode date delta court (asks qs) := by
  rw [run,Bool.and_eq_true,Bool.and_eq_true,decide_eq_true_iff,table_exact,
    BookBankGap.test_exact _ _ BookReadings.sarbash,BookBankGap.actual_range,dated_iff]

end Obligations.Audit.BookAuthorArchive
