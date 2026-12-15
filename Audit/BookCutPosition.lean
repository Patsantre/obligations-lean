import Audit.BookFilingIntersection
import Audit.BookDischargeCommon
namespace Obligations.Audit.BookCutPosition
open BookFilingIdentity BookFilingUnits BookAfterCut
open BookFill.ChargeTests (endDate)
open BookSameData (minorFile)
open Surety.Deadline
open BookBands (inside protectedUnit)
set_option maxHeartbeats 4000000
set_option maxRecDepth 8192
set_option quotPrecheck false

def pending (b : Band) : Action := {action b with filedOn := 7, withinDay := none}
variable (c : File minorFile) (p q : List Band)
def journal := p.map action ++ q.map pending
def report := {c with filings := journal p q}
local notation "T" => (book minorFile c.ps c.t.day).file.terms
local notation "K" => (book minorFile c.ps c.t.day).file.loan.id

theorem arrive (b : Band) :
    BookBands.admitted T K 1 .principal c.t.day (pending b) = true := by
  change (true && decide (7 ≤ c.t.day) && true) = true
  rw [decide_eq_true (show 7 ≤ c.t.day from c.t.afterCut)]
  rfl

theorem unitsAt (time : 7 ≤ c.window.last) (v : Bool) (i : Nat) :
    protectedUnit T K 1 .principal c.window c.t.day (some endDate) (journal p q) (unpaid c) v i ↔
    inside (unpaid c) i ∧ BookBands.hit (if v then p else p ++ q) i := by
  have le : 7 ≤ c.t.day := c.t.afterCut
  have cut : (some endDate).any (fun m => decide (m.day ≤ c.t.day)) = true :=
    decide_eq_true c.t.afterCut
  constructor
  · rintro ⟨a,_,h|⟨x,h,_,k,w⟩⟩
    · exact False.elim (h cut)
    rw [journal,ChoiceLossBook.mem_append] at h
    rcases h with h|h
    · obtain ⟨b,m,rfl⟩ := List.mem_map.mp h
      refine ⟨a,b,?_,k⟩
      cases v
      · exact (ChoiceLossBook.mem_append ..).mpr (.inl m)
      exact m
    obtain ⟨b,m,rfl⟩ := List.mem_map.mp h
    change Weight.needsAssessment = .confirmed ∨ v = false ∧ Weight.needsAssessment = .needsAssessment at w
    rcases w with h|⟨rfl,_⟩
    · contradiction
    exact ⟨a,b,(ChoiceLossBook.mem_append ..).mpr (.inr m),k⟩
  rintro ⟨a,b,m,k⟩
  have prev (h : b ∈ p) : protectedUnit T K 1 .principal c.window c.t.day (some endDate)
      (journal p q) (unpaid c) v i := by
    have mem : action b ∈ journal p q := (ChoiceLossBook.mem_append ..).mpr (.inl (List.mem_map_of_mem _ h))
    exact ⟨a,.inr ⟨_,mem,arrived c b,k,(BookBands.term_weight c.window c.t.day endDate v
      (action b) (.inl rfl)).mpr ⟨Nat.le_trans (by decide : 6 ≤ 7) le,Nat.le_trans (by decide : 6 ≤ 7) time⟩⟩,
      .inr ⟨_,mem,arrived c b,k,Or.inl rfl⟩⟩
  cases v with
  | true => exact prev m
  | false =>
    change b ∈ p ++ q at m
    rcases (ChoiceLossBook.mem_append ..).mp m with h|h
    · exact prev h
    have mem : pending b ∈ journal p q := (ChoiceLossBook.mem_append ..).mpr (.inr (List.mem_map_of_mem _ h))
    exact ⟨a,.inr ⟨_,mem,arrive c b,k,(BookBands.term_weight c.window c.t.day endDate false
      (pending b) (.inl rfl)).mpr ⟨le,time⟩⟩,.inr ⟨_,mem,arrive c b,k,Or.inr ⟨rfl,rfl⟩⟩⟩

theorem limits (time : 7 ≤ c.window.last) :
    (detailed c (journal p q)).confirmed = coveredUnits (unpaid c) p ∧
    BookBands.upper (detailed c (journal p q)) = coveredUnits (unpaid c) (p ++ q) := by
  have eq (v : Bool) :
      BookBands.count (protectedUnit T K 1 .principal c.window c.t.day (some endDate)
        (journal p q) (unpaid c) v) (unpaid c).past = coveredUnits (unpaid c) (if v then p else p ++ q) := by
    rw [BookBands.covered_exact]
    exact BookBands.congr_count _ fun i _ => unitsAt c p q time v i
  exact ⟨(BookBands.confirmed_count T K 1 .principal c.window c.t.day (some endDate)
    (journal p q) (unpaid c)).trans (eq true),
    (BookBands.upper_count T K 1 .principal c.window c.t.day (some endDate)
    (journal p q) (unpaid c)).trans (eq false)⟩

theorem checkPending (b : Band) (time : 7 ≤ c.window.last) (ok : valid b) :
    localCheck c (pending b) := by
  let n := b.past - b.first
  let f := {filed n with atTime := endDate}
  have le : n ≤ 700 := by unfold valid at ok; omega
  have eq : brief (pending b) = [f] := rfl
  have sm : BookChronology.summaryOf (book minorFile c.ps c.t.day) endDate c.t.day (brief (pending b)) =
      ⟨n,0,0⟩ := by
    rw [eq]
    unfold BookChronology.summaryOf BookChronology.scan
    rw [List.forIn_cons,BookAfterCutOrder.step_eq]
    change BookAfterCutOrder.update minorFile c.ps c.t.day f ⟨0,0,0⟩ = _
    unfold BookAfterCutOrder.update
    rw [if_neg (by intro k; exact Bool.false_ne_true k : ¬ BookAfterCutOrder.ignoreClaim minorFile f = true)]
    change (⟨0 + min n 700,0,0⟩ : BookChronology.State) = _
    rw [Nat.min_eq_left le,Nat.zero_add]
  have h := limits c [] [b] time
  have l : (detailed c [pending b]).confirmed = 0 := h.1
  have u : BookBands.upper (detailed c [pending b]) = coveredUnits (unpaid c) [b] := h.2
  have t : 6 ≤ c.window.last := by omega
  have a : coveredUnits (unpaid c) [b] = b.past - max (unpaid c).first b.first :=
    congrArg Protected.confirmed ((coverage c [b] t).symm.trans (single c b t ok))
  rw [localCheck,sm,BookBands.within,l,u,a]
  simp only [BookChronology.lo,BookChronology.hi]
  omega

structure HistoryAtCut where
  prior : List Band
  disputed : List Band
  good : ∀ b ∈ prior ++ disputed, valid b

variable (s : HistoryAtCut)
def view := report c s.prior s.disputed
def value (k : Nat) := answer c (s.prior ++ s.disputed.take k)

theorem endpoints (time : 7 ≤ c.window.last) :
    bottom (view c s) = value c s 0 ∧ top (view c s) = value c s s.disputed.length := by
  have both : ∀ x ∈ (view c s).filings, BookBands.direct x ∧ localCheck (view c s) x := by
    intro x h
    change x ∈ s.prior.map action ++ s.disputed.map pending at h
    rw [ChoiceLossBook.mem_append] at h
    rcases h with h|h
    · obtain ⟨b,m,rfl⟩ := List.mem_map.mp h
      exact ⟨.inl rfl,localOK c b (by omega) (s.good b ((ChoiceLossBook.mem_append ..).mpr (.inl m)))⟩
    obtain ⟨b,m,rfl⟩ := List.mem_map.mp h
    exact ⟨.inl rfl,checkPending c b time (s.good b ((ChoiceLossBook.mem_append ..).mpr (.inr m)))⟩
  obtain ⟨l,u⟩ := full _ (allRows (view c s) (fun x m => (both x m).1) (fun x m => (both x m).2))
  rw [l,u]
  obtain ⟨a,b⟩ := limits c s.prior s.disputed time
  simp only [firm,potential,view,report,value,answer,List.take_zero,List.append_nil,List.take_length]

  exact ⟨congrArg (min c.t.amount) a,congrArg (min c.t.amount) b⟩

theorem mono (i j : Nat) (h : i ≤ j) : value c s i ≤ value c s j := by
  have m : coveredUnits (unpaid c) (s.prior ++ s.disputed.take i) ≤
      coveredUnits (unpaid c) (s.prior ++ s.disputed.take j) :=
    BookDischarge.monotone ⟨unpaid c,s.prior,s.disputed,0⟩ i j h
  unfold value answer
  omega

theorem exactChoice (time : 7 ≤ c.window.last) (k : Nat) (hk : k ≤ s.disputed.length) :
    agrees (view c s) (value c s k) ∧
    guide (value c s k) (view c s) (short (view c s)) = value c s k := by
  suffices a : agrees (view c s) (value c s k) from ⟨a,pinned _ _ a⟩
  rw [BookFilingIdentity.range,(endpoints c s time).1,(endpoints c s time).2]
  exact ⟨mono c s 0 k (Nat.zero_le _),mono c s _ _ hk⟩

theorem missed (time : 7 ≤ c.window.last) (n : Nat) :
    (agrees (view c s) n ∧ ¬ ∃ k ≤ s.disputed.length, value c s k = n) ↔
    ∃ k < s.disputed.length, value c s k < n ∧ n < value c s (k+1) := by
  rw [BookFilingIdentity.range,(endpoints c s time).1,(endpoints c s time).2]
  constructor
  · rintro ⟨⟨lo,hi⟩,no⟩
    suffices step : ∀ j ≤ s.disputed.length, n ≤ value c s j →
        ∃ k < j, value c s k < n ∧ n < value c s (k+1) from step _ (Nat.le_refl _) hi
    intro j
    induction j with
    | zero =>
      intro _ h
      exact False.elim (no ⟨0,Nat.zero_le _,Nat.le_antisymm lo h⟩)
    | succ j ih =>
      intro bound h
      by_cases low : n ≤ value c s j
      · obtain ⟨k,hk,v⟩ := ih (by omega) low
        exact ⟨k,by omega,v⟩
      have ne : value c s (j+1) ≠ n := fun e => no ⟨_,bound,e⟩
      exact ⟨j,by omega,by omega,by omega⟩
  rintro ⟨k,hk,a,b⟩
  have l := mono c s 0 k (Nat.zero_le _)
  have u := mono c s (k+1) s.disputed.length hk
  refine ⟨⟨by omega,by omega⟩,?_⟩
  rintro ⟨j,_,e⟩
  by_cases h : j ≤ k
  · have := mono c s j k h
    omega
  have := mono c s (k+1) j (by omega)
  omega

end Obligations.Audit.BookCutPosition
