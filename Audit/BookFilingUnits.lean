import Audit.BookFilingFamily
namespace Obligations.Audit.BookFilingUnits
open BookFilingIdentity BookAfterCut
open BookFill.ChargeTests (endDate)
open BookSameData (minorFile)
open Surety.Deadline
open BookBands (inside protectedUnit present supports)
set_option maxHeartbeats 4000000
set_option maxRecDepth 8192

def action (b : Band) : Action :=
  ⟨"поставка","поручительство","К","П",1,.principal,b,6,.ordinary .court,some 0⟩

def valid (b : Band) := 1400 ≤ b.first ∧ b.first ≤ b.past ∧ b.past ≤ 2100

variable (c : File minorFile) (bs : List Band)
set_option quotPrecheck false
local notation "T" => (book minorFile c.ps c.t.day).file.terms
local notation "K" => (book minorFile c.ps c.t.day).file.loan.id
local notation "X" => bs.map action

theorem arrived (b : Band) :
    BookBands.admitted T K 1 .principal c.t.day (action b) = true := by
  have le : 6 ≤ c.t.day := Nat.le_trans (by decide : 6 ≤ endDate.day) c.t.afterCut
  change (true && decide (6 ≤ c.t.day) && true) = true
  rw [decide_eq_true le]
  rfl

theorem units (time : 6 ≤ c.window.last) (certain : Bool) (i : Nat) :
    protectedUnit T K 1 .principal c.window c.t.day (some endDate) X (unpaid c) certain i ↔
    inside (unpaid c) i ∧ BookBands.hit bs i := by
  have le : 6 ≤ c.t.day := Nat.le_trans (by decide : 6 ≤ endDate.day) c.t.afterCut
  have cut : (some endDate).any (fun m => decide (m.day ≤ c.t.day)) = true :=
    decide_eq_true c.t.afterCut
  constructor
  · rintro ⟨a,_,h|⟨x,h,_,k,_⟩⟩
    · exact False.elim (h cut)
    obtain ⟨b,m,rfl⟩ := List.mem_map.mp h
    exact ⟨a,b,m,k⟩
  rintro ⟨a,b,m,k⟩
  have ok : BookBands.direct (action b) := Or.inl rfl
  have mem : action b ∈ X := List.mem_map_of_mem _ m
  exact ⟨a,.inr ⟨_,mem,arrived c b,k,(BookBands.term_weight c.window c.t.day endDate certain
    (action b) ok).mpr ⟨le,time⟩⟩,.inr ⟨_,mem,arrived c b,k,Or.inl rfl⟩⟩

theorem coverage (time : 6 ≤ c.window.last) :
    detailed c X = ⟨coveredUnits (unpaid c) bs,0⟩ := by
  have eq (v : Bool) :
      BookBands.count (protectedUnit T K 1 .principal c.window c.t.day (some endDate)
        X (unpaid c) v) (unpaid c).past = coveredUnits (unpaid c) bs := by
    rw [BookBands.covered_exact]
    exact BookBands.congr_count _ fun i _ => units c bs time v i
  have firm : (detailed c X).confirmed = coveredUnits (unpaid c) bs :=
    (BookBands.confirmed_count T K 1 .principal c.window c.t.day (some endDate) X (unpaid c)).trans (eq true)
  have cap : (detailed c X).confirmed + (detailed c X).undecided = coveredUnits (unpaid c) bs :=
    (BookBands.upper_count T K 1 .principal c.window c.t.day (some endDate) X (unpaid c)).trans (eq false)
  have ext (x : Protected) (y : Nat) (l : x.confirmed = y) (u : x.confirmed + x.undecided = y) : x = ⟨y,0⟩ := by
    cases x
    simp only [Protected.mk.injEq] at *
    omega
  exact ext _ _ firm cap

theorem single (b : Band) (time : 6 ≤ c.window.last) (ok : valid b) :
    detailed c [action b] = ⟨b.past - max (unpaid c).first b.first,0⟩ := by
  have h := coverage c [b] time
  change detailed c [action b] = _ at h
  rw [h,BookBands.covered_exact]
  have eq : BookBands.count (fun i => inside (unpaid c) i ∧ BookBands.hit [b] i) (unpaid c).past =
      BookBands.count (fun i => max (unpaid c).first b.first ≤ i ∧ i < b.past) (unpaid c).past := by
    apply BookBands.congr_count
    intro i hi
    simp [BookBands.hit,inside]
    omega
  have past : (unpaid c).past = 2100 := rfl
  rw [eq,BookBands.interval_count,past,Nat.min_eq_right ok.2.2]

def filed (n : Nat) : Surety.Filing String String :=
  ⟨"поставка","поручительство","К","П",⟨6,0⟩,.court,n⟩

theorem summary (b : Band) (ok : valid b) :
    BookChronology.summaryOf (book minorFile c.ps c.t.day) endDate c.t.day (brief (action b)) =
      ⟨0,b.past - b.first - ((unpaid c).first - 1400),b.past - b.first⟩ := by
  let n := b.past - b.first
  have le : n ≤ 700 := by unfold valid at ok; omega
  have eq : brief (action b) = [filed n] := rfl
  rw [eq]
  unfold BookChronology.summaryOf BookChronology.scan
  rw [List.forIn_cons,BookAfterCutOrder.step_eq]
  change BookAfterCutOrder.update minorFile c.ps c.t.day (filed n) ⟨0,0,0⟩ = _
  unfold BookAfterCutOrder.update
  rw [if_neg (by intro k; exact Bool.false_ne_true k : ¬ BookAfterCutOrder.ignoreClaim minorFile (filed n) = true)]
  change (⟨0,max 0 (min n 700 - ((unpaid c).first - 1400)),0 + min n 700⟩ : BookChronology.State) = _
  rw [Nat.min_eq_left le,Nat.zero_add,Nat.max_eq_right (Nat.zero_le _)]

theorem localOK (b : Band) (time : 6 ≤ c.window.last) (ok : valid b) :
    localCheck c (action b) := by
  rw [localCheck,summary c b ok,single c b time ok]
  simp only [BookBands.within,BookChronology.lo,BookChronology.hi,BookBands.upper]
  unfold valid at ok
  omega

def family (c : File minorFile) :=
  6 ≤ c.window.last ∧ ∃ bs : List Band, (∀ b ∈ bs, valid b) ∧ c.filings = bs.map action

theorem ready (h : family c) : BookFilingFamily.direct c := by
  obtain ⟨time,parts,v,eq⟩ := h
  constructor <;> intro x m <;> rw [eq] at m <;> obtain ⟨b,k,rfl⟩ := List.mem_map.mp m
  · exact Or.inl rfl
  exact localOK c b time (v b k)

def answer := min c.t.amount (coveredUnits (unpaid c) bs)
theorem unique (time : 6 ≤ c.window.last) (v : ∀ b ∈ bs, valid b)
    (eq : c.filings = X) : bottom c = answer c bs ∧ top c = answer c bs := by
  have d := ready c ⟨time,bs,v,eq⟩
  obtain ⟨l,u⟩ := full c (allRows c d.1 d.2)
  rw [l,u,firm,potential,eq,coverage c bs time]
  exact ⟨rfl,rfl⟩

open BookFilingFamily
open BookSameData (Expenses View)
variable (e : Expenses) (xs : List BookShareHistory.Row) (zs : List BookBeneficiary.Point)
    (r : Policy)

theorem union105 (start : View minorFile) (bg : BookAcrossPayments.background e xs zs)
    (time : 6 ≤ c.window.last) (v : ∀ b ∈ bs, valid b) (eq : c.filings = X) (n : Nat) :
    (∃ k, common e xs zs r minorFile k ∧ ∃ g, respond r family g ∧ g c (short c) = n) ↔
      n = answer c bs := by
  have scope : fine e xs zs r family :=
    (fine105 e xs zs r family start).mpr ⟨bg,fun a h =>
      nonempty a (allRows a (ready a h).1 (ready a h).2)⟩
  obtain ⟨l,u⟩ := unique c bs time v eq
  rw [answer105 e xs zs r family start c ⟨time,bs,v,eq⟩,and_iff_right scope,l,u]
  omega

end Obligations.Audit.BookFilingUnits
