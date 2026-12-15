import Audit.BookCascadeRecords
namespace Obligations.Audit.BookCascade
open BookRefund BookImpute
open BookApportion (Amounts distinct uniqueNames)
open Surety (Moment)
open ClaimTransfer.Statutory (Evidence)
set_option maxRecDepth 8192
set_option maxHeartbeats 2000000

def respects (rank : String → Key) : Groups → Bool
  | [] => true
  | g::gs => !g.isEmpty &&
    g.all (fun i => (g.all fun j => decide (rank i = rank j)) &&
      (keys gs).all (fun j => precedes (rank i) (rank j))) && respects rank gs

inductive Basis where
  | ordinary (rank : String → Key)
  | directed (id : String)
  | special (groups : Groups)
  | unknown

structure Facts where
  source : BookPriority.Level → BookPriority.Status
  basis : Basis

def ranking (f : Facts) (ks : List String) (gs : Groups) :=
  decide (BookPriority.search f.source (BookPriority.route .enrichment) = .chosen .obligations) &&
  uniqueNames (keys gs) && (keys gs).all (fun i => decide (i ∈ ks)) &&
  match f.basis with
  | .unknown => false
  | .ordinary rank => ks.all (fun i => decide (i ∈ keys gs)) && respects rank gs
  | .directed id => decide (gs = [[id]])
  | .special given => decide (gs = given)

def ordered : List Step → Bool
  | [] => true
  | s::ss => ss.all (fun t => s.wire.time.before t.wire.time) && ordered ss

def timely (cut : Moment) (cs : List Case) (s : Step) :=
  !cut.before s.wire.time && decide (0 < s.wire.units) &&
    cs.all (fun c => c.t.time.before s.wire.time &&
      decide (c.t.payer = s.wire.receiver ∧ c.t.recipient = s.wire.sender))

def lineOK (ks : List String) (s : Step) (b x : Amounts) :=
  decide (execute (view b s.groups) s.wire.units = some (view x s.groups)) &&
    ks.all (fun i => decide (i ∉ keys s.groups → x i = 0))

def replay (cut : Moment) (cs : List Case) : List Step → Amounts → Bool
  | [],_ => true
  | s::ss,b => lineOK (ids cs) s b (distributed cut cs s) &&
    replay cut cs ss (reduceBy b (distributed cut cs s))

variable (cut seen : Moment) (os : Sources) (cs : List Case) (ss : List Step)
  (facts : String → Facts)

theorem replay_exact (b : Amounts) : replay cut cs ss b = true ↔ follows (distributed cut cs) ss b := by
  induction ss generalizing b with
  | nil => simp [replay,follows]
  | cons s ss ih =>
    rw [replay,follows,lawful,Bool.and_eq_true,ih,lineOK,Bool.and_eq_true,decide_eq_true_eq,
      BookImpute.run,List.all_eq_true]
    simp only [decide_eq_true_eq]
    constructor
    · rintro ⟨⟨a,each⟩,tail⟩
      refine ⟨⟨a,fun i m => ?_⟩,tail⟩
      by_cases k : i ∈ ids cs
      · exact each i k m
      exact off _ cs i k
    rintro ⟨⟨a,e⟩,tail⟩
    exact ⟨⟨a,fun i _ => e i⟩,tail⟩

def cleared := ordered ss = true ∧ ∀ s ∈ ss, timely cut cs s = true ∧
    ranking (facts s.wire.id) (ids cs) s.groups = true

def agreed := backed cut seen os cs (wires ss) ∧ cleared cut cs ss facts ∧
    follows (distributed cut cs) ss (opening cs)

def verify :=
  audit cut seen os cs (wires ss) && ordered ss &&
  ss.all (fun s => timely cut cs s && ranking (facts s.wire.id) (ids cs) s.groups) &&
  replay cut cs ss (opening cs)

theorem exact_check : verify cut seen os cs ss facts = true ↔ agreed cut seen os cs ss facts := by
  simp only [verify,agreed,cleared,Bool.and_eq_true,List.all_eq_true,audit_exact,replay_exact,and_assoc]

theorem ready (h : cleared cut cs ss facts) : wellFormed ss := by
  intro s m
  have a := (h.2 s m).2
  simp only [ranking,Bool.and_eq_true,BookApportion.names] at a
  exact a.1.1.2

end Obligations.Audit.BookCascade
