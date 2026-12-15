import Audit.ActPayments

namespace Obligations.Audit.ActPayments
open Consistency Composition ArchiveCalendar ArchiveChanges ArchivePeriods ArchiveAdjustment
open CourtAwardParagraphs CourtArchiveRealization CourtCappedHistory Damages
open SettlementPaths (Date)
open Surety (Moment)
variable {K P T : Type} [DecidableEq K] [DecidableEq P]

def extract (s : Source K P) (d : Observation) : Option Nat → Except (Issue K) (Option Amounts)
  | none => .ok none
  | some n => (read (d.fromFile s.file) n).map some

def validRow (s : Source K P) (d : Observation) (o : Outcome) (x : Option Amounts) :=
  extract s d o.choice = .ok x ∧
  match x with
  | none => o.choice = none ∧ o.balances d.cut d.known = none ∧ ∀ k, ledger x k = none
  | some v => ∃ n p q, o.choice = some n ∧ o.balances d.cut d.known = some (p,q) ∧
      posting d v ∧ ledger x .closing = some (p+q) ∧
      ∀ b : Basis s.hearing (d.fromFile s.file),
        v = amounts (data b) n ∧ ledger x .excess = some (excess (data b) n)

theorem realize (s : Source K P) (d : Observation) (ok : Valid s d) (o : Outcome) (w : AtDate s d o) :
    ∃ x, validRow s d o x := by
  have branch := (w.2 d (.head _)).2.2.2
  cases h : o.choice with
  | none =>
    rw [h] at branch
    exact ⟨none,by rw [h]; rfl,h,branch.2,fun _ => rfl⟩
  | some n =>
    rw [h] at branch
    obtain ⟨⟨p,q⟩,balance,all⟩ := branch
    obtain ⟨b⟩ := ok.accounts d (.head _)
    have readB := read_exact b n
    have result : p + q = gross (data b) n - (data b).paid := due b n _ (all b)
    refine ⟨some (amounts (data b) n),?_,n,p,q,h,balance,posted d (clock s d ok) _,?_,?_⟩
    · simp only [h,extract,readB]; rfl
    · change some (gross (data b) n - min (data b).paid (gross (data b) n)) = some (p+q)
      congr 1
      omega
    intro b'
    have eq := Except.ok.inj (readB.symm.trans (read_exact b' n))
    refine ⟨eq,?_⟩
    rw [eq]
    change some ((data b').paid - min (data b').paid (gross (data b') n)) =
      some ((data b').paid - gross (data b') n)
    congr 1
    omega

variable (s : Source K P) (es : List (Entry K P)) (dates : T → Observation)
  (ok : Ready s es dates) (o : Option K → Outcome) (w : Realizes s es dates o)

def rows (r : T → Option Amounts) :=
  ∀ t, validRow (view s es (dates t)) (dates t) (o (key es (dates t).known)) (r t)

theorem assemble : ∃ r, rows s es dates o r :=
  Classical.axiomOfChoice fun t => realize _ _ (ok.2.2 t) _ (w t)

theorem unique (r r' : T → Option Amounts)
    (one : rows s es dates o r) (two : rows s es dates o r') : r = r' :=
  funext fun t => Except.ok.inj ((one t).1.symm.trans (two t).1)

end Obligations.Audit.ActPayments
