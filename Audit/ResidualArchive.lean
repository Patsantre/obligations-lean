import Audit.ResidualAward

namespace Obligations.Audit.ResidualArchive
open Consistency Composition Damages CourtOffsetConsistency CourtCappedAward CourtAwardEvidence
open CourtCappedHistory CourtAwardParagraphs CourtAwardRange Repeated AwardCredits ResidualAward
open Repeated.AwardsLedger (Snapshot view)
open AwardArchive (Request atDate)

variable {K P I : Type} [DecidableEq K] [DecidableEq P]
variable (h : Hearing K P) (terms : TariffFile K P) (f : File K P) (r : Request)

/-- До выбора присуждения проверяются только общие факты.
Предел запрашивается для остатка при конкретном присуждении. -/
def load : Except (Issue K) (Snapshot K P × List (Receipt K P)) := do
  let file := atDate f r
  let hearing := {h with assessment := {h.assessment with cut := r.cut, knownThrough := r.known}}
  if file.completeThrough.before r.cut then throw .incomplete
  let rows ← file.entries r.cut r.known
  let restored := rows.filter (fun row => row.credit matches .restored _)
  let loss ← file.assessLoss restored r.cut r.known
  let ledger : OffsetDamagesConsistency.History K P :=
    ⟨file,0,loss,restored,rows.filter (·.credit == .paidPenalty),rows.filter (·.credit == .paidDamages)⟩
  checkFacts hearing terms
  let span ← available hearing terms file
  return (⟨r.cut,r.known,ledger,r.observed,span⟩,rows)

variable (s : Snapshot K P) (rows : List (Receipt K P))

structure Linked : Prop where
  cut : s.cut = r.cut
  known : s.known = r.known
  history : s.ledger.file = atDate f r
  observed : s.observed = r.observed
  complete : s.ledger.file.completeThrough.before s.cut = false
  read : s.ledger.file.entries s.cut s.known = .ok rows
  facts : checkFacts (view h s) terms = .ok ()
  rangeOk : available (view h s) terms s.ledger.file = .ok s.range
  value : s.ledger.file.assessLoss
    (rows.filter (fun row => row.credit matches .restored _)) s.cut s.known = .ok s.ledger.loss

theorem loaded (ok : load h terms f r = .ok (s,rows)) : Linked h terms f r s rows := by
  simp only [load,bind,Except.bind,pure,Except.pure,throw,MonadExceptOf.throw] at ok
  split at ok
  · contradiction
  rename_i complete
  split at ok
  · contradiction
  rename_i xs read
  split at ok
  · contradiction
  rename_i loss assessed
  split at ok
  · contradiction
  rename_i unit facts
  cases unit
  split at ok
  · contradiction
  rename_i span checked
  cases ok
  exact ⟨rfl,rfl,rfl,rfl,by simpa using complete,read,facts,checked,assessed⟩

def ledger (x : Linked h terms f r s rows) : Ledger (view h s) s.ledger.file :=
  ⟨_,_,_,s.ledger.loss,x.complete,ReceiptHistory.select_checked _ _ _ _ x.read,
    ReceiptHistory.select_checked _ _ _ _ x.read,ReceiptHistory.select_checked _ _ _ _ x.read,x.value⟩

def cut : Cut K P := ⟨s.cut,s.known,s.ledger.file,0⟩

def Balances (n : Nat) (v : State) :=
  let pair := (v.due.first,v.due.second)
  balancesAt (view h s).assessment s.ledger.file n = .ok pair ∧
  ∀ b : Basis h (cut s), supports b n pair

theorem transfer (ok : Linked h terms f r s rows) (n z : Nat)
    (bound : measure s.ledger.file s.cut s.known (s.ledger.loss.net-n) = .ok z) :
    Balances h s n (state rows n z) := by
  have eq := settled _ _ (ledger _ _ _ _ _ _ ok) n bound
  have pp : sumCredits (ledger _ _ _ _ _ _ ok).penalties .paidPenalty = sumCredits rows .paidPenalty := by
    exact PerformanceInKind.CourtPayment.sumCredits_filter rows .paidPenalty
      (fun r => r.credit == .paidPenalty) (by intro r _ e; simp [e])
  have dd : sumCredits (ledger _ _ _ _ _ _ ok).damages .paidDamages = sumCredits rows .paidDamages := by
    exact PerformanceInKind.CourtPayment.sumCredits_filter rows .paidDamages
      (fun r => r.credit == .paidDamages) (by intro r _ e; simp [e])
  rw [pp,dd] at eq
  unfold state
  rw [run_exact]
  exact ⟨eq,fun b => (supports_exact ..).mpr eq⟩

def Paid (n : Nat) :=
  ∃ z v, measure s.ledger.file s.cut s.known (s.ledger.loss.net-n) = .ok z ∧
    Trace s.cut s.known (due n z) rows v ∧
    Balances h s n v ∧
    s.observed.holds (.settled n v.due.first v.due.second) ∧
    v.due.total + sumCredits rows .paidPenalty + sumCredits rows .paidDamages = n+z+v.extra

theorem paid_iff (ok : Linked h terms f r s rows) (n : Nat) :
    Paid h s rows n ↔ numeric s rows n := by
  have clock : s.known.before s.cut = false := ((facts_exact ..).mp ok.facts).2.1
  constructor
  · rintro ⟨z,v,checked,trace,_,observed,_⟩
    rw [(trace_iff _ _ clock ..).mp trace] at observed
    exact ⟨z,checked,observed⟩
  · rintro ⟨z,bound,obs⟩
    exact ⟨z,state rows n z,bound,(trace_iff _ _ clock ..).mpr rfl,
      transfer _ _ _ _ _ _ ok n z bound,obs,AwardCredits.balance _ _⟩

def Verified (x : Option Nat) :=
  let g := view h s
  Witness PenaltyConsistency.model (g.tariffAssessment terms) (some g.assessment.history.accrued) ∧
  Witness PenaltyConsistency.court g.assessment x ∧
  (∀ doc, f.penalty = some doc → r.known.before doc.known = false → x = some doc.decision.awarded) ∧
  match x with
  | none => PenaltyConsistency.court.gap g.assessment () ∧ s.observed.gapAllowed
  | some n => Paid h s rows n

theorem verified_iff (ok : Linked h terms f r s rows) (x : Option Nat) :
    Verified h terms f r s rows x ↔ allowed s rows x := by
  obtain ⟨inc,valid⟩ := (facts_exact ..).mp ok.facts
  have tariff : (view h s).checkTariff terms s.ledger.file = .ok () := by
    have result := ok.rangeOk
    cases checked : (view h s).checkTariff terms s.ledger.file with
    | ok u => cases u; rfl
    | error err => simp [available,checked,bind,Except.bind] at result
  have eq := AwardArchive.range_of_file h terms f r s ok.history valid ok.rangeOk x
  have court : (AwardArchive.base h).admits x ↔ Witness PenaltyConsistency.court (view h s).assessment x :=
    awards_exact _ valid x
  rw [court] at eq
  constructor
  · rintro ⟨_,w,doc,extra⟩
    refine ⟨eq.mpr ⟨w,doc⟩,?_⟩
    cases x with
    | none => exact extra.2
    | some n => exact (paid_iff _ _ _ _ _ _ ok n).mp extra
  · rintro ⟨within,obs⟩
    obtain ⟨w,doc⟩ := eq.mp within
    refine ⟨tariff_witness _ _ _ inc tariff,w,doc,?_⟩
    cases x with
    | none => exact ⟨⟨w.1.1,w.1.2.1,w.1.2.2.1⟩,obs⟩
    | some n => exact (paid_iff _ _ _ _ _ _ ok n).mpr obs

section Family
variable (requests : I → Request) (snap : I → Snapshot K P) (journal : I → List (Receipt K P))

def paid (i : I) := sumCredits (journal i) .paidPenalty

def Start (k : Nat) := k = 0 ∨ ∃ i, paid journal i = k

/-- Выбирается последняя достигнутая граница. Для любого среза с
большей суммой платежей разрешена левая часть его диапазона. -/
def segment (cap k : Nat) (i : I) :=
  band (snap i) (journal i) k (if paid journal i ≤ k then cap else min cap (paid journal i))

theorem start_exists (n : Nat) :
    ∃ k, Start journal k ∧ k ≤ n ∧ ∀ i, paid journal i ≤ n → paid journal i ≤ k := by
  induction n with
  | zero => exact ⟨0,.inl rfl,Nat.le_refl _,fun _ le => le⟩
  | succ n ih =>
    by_cases hit : ∃ i, paid journal i = n+1
    · exact ⟨_,.inr hit,Nat.le_refl _,fun _ le => le⟩
    obtain ⟨k,hk,le,prior⟩ := ih
    refine ⟨k,hk,by omega,fun i w => prior i ?_⟩
    have ne : paid journal i ≠ n+1 := fun e => hit ⟨i,e⟩
    omega

theorem common_numeric (cap : Nat) (i₀ : I) :
    (∃ n, n ≤ cap ∧ ∀ i, allowed (snap i) (journal i) (some n)) ↔
      ∃ k, Start journal k ∧ k ≤ cap ∧ Pairwise (segment snap journal cap k) := by
  constructor
  · rintro ⟨n,limit,all⟩
    obtain ⟨k,hk,le,prev⟩ := start_exists journal n
    have mem (i) : segment snap journal cap k i n := by
      refine ⟨le,?_,all i⟩
      split
      · exact limit
      · rename_i high
        have more : ¬ paid journal i ≤ n := fun p => high (prev _ p)
        omega
    exact ⟨k,hk,by omega,fun i j => ⟨n,mem i,mem j⟩⟩
  · rintro ⟨k,_,_,pairs⟩
    have intervals (i) : NatInterval (segment snap journal cap k i) := by
      apply convex
      change _ ≤ paid journal i ∨ paid journal i ≤ k
      split <;> omega
    have limit (i n) (ok : segment snap journal cap k i n) : n ≤ cap := by
      have le := ok.2.1
      split at le <;> omega
    obtain ⟨n,bound,all⟩ := shared_nat_of_pairs _ cap intervals
      (clip _ i₀ cap (limit i₀) intervals pairs)
    exact ⟨n,bound,fun i => (all i).2.2⟩

def Joint (x : Option Nat) := ∀ i, Verified h terms f (requests i) (snap i) (journal i) x

theorem joint_iff
    (accepted : ∀ i, load h terms f (requests i) = .ok (snap i,journal i)) (i₀ : I) :
    (∃ x, Joint h terms f requests snap journal x) ↔
      (∀ i, allowed (snap i) (journal i) none) ∨
      ∃ k, Start journal k ∧ k ≤ h.assessment.history.accrued.amount ∧
        Pairwise (segment snap journal h.assessment.history.accrued.amount k) := by
  have cert (i) := loaded _ _ _ _ _ _ (accepted i)
  have eq (x) : Joint h terms f requests snap journal x ↔ ∀ i, allowed (snap i) (journal i) x :=
    forall_congr' (fun i => verified_iff _ _ _ _ _ _ (cert i) x)
  rw [← common_numeric _ _ _ i₀]
  constructor
  · rintro ⟨_ | n,w⟩
    · exact .inl ((eq _).mp w)
    · exact .inr ⟨n,(w i₀).2.1.1.2.2.1,(eq _).mp w⟩
  · rintro (gap | ⟨n,_,all⟩)
    · exact ⟨none,(eq _).mpr gap⟩
    · exact ⟨some n,(eq _).mpr all⟩

end Family
end Obligations.Audit.ResidualArchive
