import Audit.BookUndueIntegration
namespace Obligations.Audit.BookRefund
open BookUndue BookApportion
open Surety (Moment)
open ClaimTransfer.Statutory (Evidence)
set_option maxRecDepth 8192
set_option maxHeartbeats 2000000

structure Case where
  t : Transfer
  p : Proof
  journal : List Row
  remaining : Nat

abbrev Sources := FormationCheck.Sources String

variable (cut seen : Moment) (os : Sources) (c : Case)
def actual := (through c.t cut c.journal).toOption.getD []
def approved := recorded c.t c.p cut seen c.journal os c.remaining

def check : Bool :=
  match FormationCheck.lookup os (origin c.t c.p).target with
  | .error _ => false
  | .ok o => decide (o = origin c.t c.p) &&
    decide ((balance c.t c.p cut seen c.journal).toOption = some c.remaining)

theorem check_exact : check cut seen os c = true ↔ approved cut seen os c := by
  unfold approved recorded check
  cases FormationCheck.lookup os (origin c.t c.p).target <;>
    cases balance c.t c.p cut seen c.journal <;> simp [Except.toOption]

theorem actual_exact (h : approved cut seen os c) :
    through c.t cut c.journal = .ok (actual cut c) ∧
    (∀ r ∈ actual cut c, proper c.t r) ∧ total (actual cut c) + c.remaining = c.p.portion := by
  obtain ⟨_,rs,eq,all,pay⟩ := (balance_exact ..).mp h.2
  simp only [actual,eq,Except.toOption,Option.getD]
  exact ⟨trivial,all,pay⟩

def entries (cs : List Case) := cs.bind (actual cut)
def ids (cs : List Case) := cs.map (fun d => d.t.id)

def portions : List Case → Nat
  | [] => 0
  | d::ds => d.p.portion + portions ds

def outstanding : List Case → Nat
  | [] => 0
  | d::ds => d.remaining + outstanding ds

theorem total_append (rs ss : List Row) : total (rs ++ ss) = total rs + total ss := by
  induction rs with
  | nil => simp [total]
  | cons r rs ih => simp [total] at *; omega

theorem books (cs : List Case) (h : ∀ d ∈ cs, approved cut seen os d) :
    total (entries cut cs) + outstanding cs = portions cs := by
  induction cs with
  | nil => rfl
  | cons d ds ih =>
    have a := (actual_exact _ _ _ _ (h d (.head _))).2.2
    have b := ih (fun i m => h _ (.tail _ m))
    change total (actual cut d ++ entries cut ds) + (d.remaining + outstanding ds) =
      d.p.portion + portions ds
    rw [total_append]
    omega

end Obligations.Audit.BookRefund
