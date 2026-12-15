import Audit.BookEventScan
namespace Obligations.Audit.BookFill.Events
open Consistency Composition BookReadings BookChronology Identity
open Surety Security
variable {Id P I : Type} [DecidableEq Id] [DecidableEq P] {r : Profile}

abbrev Notices (Id P : Type) := List (Nat × Filing Id P)
def visible (log : Notices Id P) (day : Nat) (s : Filing Id P) :=
  ∃ known, (known,s) ∈ log ∧ known ≤ day

variable (ds : I → Identity.Case Id P r)
def historiesFrom (h : I → Lawsuits Id P) :=
  ∃ log : Notices Id P, ∀ i s, relevant (ds i).out.file (ds i).cut s →
    (s ∈ h i ↔ visible log (ds i).day s)

theorem empty : historiesFrom ds (fun _ => []) := by
  refine ⟨[],?_⟩
  intro i s _
  simp [visible]

theorem same_floor (o : PostedPayments Id P) (cut : Moment) (day : Nat) (xs ys : Lawsuits Id P)
    (same : ∀ s, relevant o.file cut s → (s ∈ xs ↔ s ∈ ys)) :
    (summaryOf o cut day xs).2.1 = (summaryOf o cut day ys).2.1 := by
  have bound (zs : Lawsuits Id P) (n) := scan_bound o.file cut day zs _ _ (summary_ok o cut day zs).1 n
  apply Nat.le_antisymm
  · exact (bound xs _).mpr ⟨Nat.zero_le _,fun s hit rel =>
      ((bound ys _).mp (Nat.le_refl _)).2 s ((same s rel).mp hit) rel⟩
  exact (bound ys _).mpr ⟨Nat.zero_le _,fun s hit rel =>
    ((bound xs _).mp (Nat.le_refl _)).2 s ((same s rel).mpr hit) rel⟩

theorem lower_shared (facts : consistentFacts ds (fun _ => []))
    (h : I → Lawsuits Id P) (ok : historiesFrom ds h)
    (x z : Portfolio.Address I) (edge : links ds x z) :
    Portfolio.lower (fun i => planOf (ds i)) h x = Portfolio.lower (fun i => planOf (ds i)) h z := by
  obtain ⟨i,k⟩ := x
  obtain ⟨j,l⟩ := z
  have eq : k = l := edge.1
  subst l
  have same := edge.2
  change (planOf (ds i)).low (h i) k = (planOf (ds j)).low (h j) k
  cases k
  all_goals first
    | exact payment_fields _ _ _ _ (facts.1 i j same) _ (by intro bad; cases bad) (by intro bad; cases bad)
    | exact congrArg (fun t => (planOf (ds t)).low (h t) .untouched) same
    | skip
  obtain ⟨file,dem,imp,_⟩ := facts.2 i j same
  rw [snapshot_field _ _ (h i) same file dem imp]
  obtain ⟨log,record⟩ := ok
  have rel (s) (hit : relevant (ds j).out.file (ds j).cut s) : s ∈ h i ↔ s ∈ h j := by
    have read := record i s
    rw [file,same.2.1,same.2.2] at read
    exact (read hit).trans (record j s hit).symm
  exact congrArg (min (ds j).amount) (same_floor (ds j).out _ _ _ _ rel)

theorem filings_exact (tie : I → I → Topic → Prop) (facts : consistentFacts ds (fun _ => [])) :
    JointlyRealizable (simultaneous105 ds (links ds) (historiesFrom ds) tie) ↔
      JointlyRealizable (together105 ds tie) :=
  (uniform_iff _ _ _ _ ⟨_,empty ds⟩ (lower_shared ds facts)).trans (baseline_iff ds tie facts).symm

end Obligations.Audit.BookFill.Events
