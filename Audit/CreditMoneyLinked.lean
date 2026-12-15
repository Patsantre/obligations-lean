import Audit.CreditMoneyOffset
import Audit.CreditMoneyDecision
import Audit.CreditMoneyConservation

namespace Obligations.Audit.CreditMoneyLinked
open CreditMoneyEvidence CreditMoneyVersions CreditMoneyTransitions CreditMoneyReplay
open BatchCounterSeries BatchCounterBands BatchCounterTotals BatchCounterAsOf
open BatchSetoffSeries (File Case)
open Discharge

variable {P Q R I : Type} [DecidableEq P] {keys : I → Target String P}
variable (f : File P Q R) (dir : Directory P) (a : Case P)
  (hs : List (Instruction P)) (vs : List (Posting P)) (b : Book String P)

def view (x : Version keys) :=
  x.frame.time = ⟨x.frame.time.day,0⟩ ∧ x.frame.posts = through x.frame.time.day vs ∧
  (x.book = b ∨ snapshot f dir hs x.frame.time.day = some x.book)

theorem evidence (trace : follows f dir a [] 0 hs vs)
    (last : BatchCounterClosed.finalBook f dir hs = some b)
    (x : Version keys) (h : view f dir hs vs b x) : supported f dir a hs vs x := by
  obtain ⟨time,posts,book⟩ := h
  refine ⟨time,posts,?_⟩
  rcases book with eq|snap
  · subst b
    exact CreditMoneyPosting.full _ _ _ _ _ _ trace last _
  exact CreditMoneyPosting.earlier _ _ _ _ _ _ trace _ snap

def total (i : I) : Version keys → List (Version keys) → Nat
  | _,[] => 0
  | x,y::ys => (change x y i).offset + total i y ys

def unused (n : Nat) (i : I) : Version keys → List (Version keys) → Nat
  | _,[] => 0
  | x,y::ys => CreditMoneyOffset.missed n x y i + unused n i y ys

def ending : Version keys → List (Version keys) → Version keys
  | x,[] => x
  | _,y::ys => ending y ys

def reconciled (x : Version keys) (ys : List (Version keys)) :=
  ∀ i, charge (keys i) x.frame.posts + total i x ys + unused (nominal f (keys i)) i x ys =
    charge (keys i) (ending x ys).frame.posts

theorem series (valid : acceptable f vs) (x : Version keys) (ys : List (Version keys))
    (ok : ∀ z ∈ x::ys, supported f dir a hs vs z) (clock : Ordered x ys) :
    reconciled f x ys := by
  intro i
  induction ys generalizing x with
  | nil => rfl
  | cons y ys ih =>
    rw [Ordered] at clock
    have tail := ih y (fun z m => ok z (.tail _ m)) clock.2
    have h := CreditMoneyOffset.split f dir a hs vs valid x y (ok x (.head _))
      (ok y (.tail _ (.head _))) clock.1 i
    rw [total,unused,ending,← tail,← h]
    omega

def seen (i : I) (u : Nat) (x : Version keys) :=
  JournalDelta.hit (slices (keys i) x.frame.posts) u

def uses (i : I) (u : Nat) : Version keys → List (Version keys) → Nat
  | _,[] => 0
  | x,y::ys => (if counted x y i u then 1 else 0) + uses i u y ys

theorem once (valid : acceptable f vs) (x : Version keys) (ys : List (Version keys))
    (ok : ∀ z ∈ x::ys, supported f dir a hs vs z) (clock : Ordered x ys)
    (i : I) (u : Nat) :
    (if seen i u x then 1 else 0) + uses i u x ys ≤
      (if seen i u (ending x ys) then 1 else 0) := by
  induction ys generalizing x with
  | nil => exact Nat.le_refl _
  | cons y ys ih =>
    rw [Ordered] at clock
    have tail := ih y (fun z m => ok z (.tail _ m)) clock.2
    obtain ⟨keep,fresh⟩ := CreditMoneyOffset.monotone f dir a hs vs valid x y
      (ok x (.head _)) (ok y (.tail _ (.head _))) clock.1 i
    have step : (if seen i u x then 1 else 0) + (if counted x y i u then 1 else 0) ≤
        (if seen i u y then 1 else 0) := by
      unfold seen
      cases h : counted x y i u with
      | true => simp [(fresh u h).1,(fresh u h).2]
      | false =>
        cases e : JournalDelta.hit (slices (keys i) x.frame.posts) u with
        | false => simp
        | true => simp [keep u e]
    rw [uses,ending,← Nat.add_assoc]
    exact Nat.le_trans (Nat.add_le_add_right step _) tail

def linked :=
  ∀ (J : Type) (ks : J → Target String P) (x : Version ks) (ys : List (Version ks)),
    (∀ z ∈ x::ys, view f dir hs vs b z) → Ordered x ys →
    (∀ z ∈ x::ys, supported f dir a hs vs z) ∧ reconciled f x ys ∧
    joint .designated x (due x.frame) ys (records ys) ∧
    (∀ i u, uses i u x ys ≤ 1) ∧
    ∀ ids : List J, (∀ j, j ∈ ids) →
      (CreditMoneyDecision.check ids x (fun _ => 0) ys = none ↔
        ∃ v, joint .whole x (due x.frame) ys v)

theorem assemble (trace : follows f dir a [] 0 hs vs) (valid : acceptable f vs)
    (last : BatchCounterClosed.finalBook f dir hs = some b) :
    linked f dir a hs vs b := by
  intro J ks x ys views clock
  have sources := fun z m => evidence f dir a hs vs b trace last z (views z m)
  refine ⟨sources,series f dir a hs vs valid x ys sources clock,designated x ys clock,?_,
    fun ids all => CreditMoneyDecision.exact ids all x ys⟩

  intro i u
  have bound := once f dir a hs vs valid x ys sources clock i u
  split at bound <;> split at bound <;> omega

open BatchPayments BatchSettlement BatchIdentityFields

theorem realizable (src : BatchTiming.Source P) (cut : Surety.Moment) (s : Archive P)
    (req : I → Request P) (ok : domain f dir a hs)
    (h : (BatchSetoffLink.initial f src cut s req).admissible a) :
    ∃ answers base entries ledger,
      BatchCounterJoint.joint f dir a hs src cut s req answers base entries ledger ∧
      BatchCounterCreditJoint.allCredits f dir hs entries ledger ∧
      linked f dir a hs entries ledger := by
  obtain ⟨answers,base,entries,ledger,w,all⟩ :=
    BatchCounterCreditJoint.realizable f dir a hs src cut s req ok h
  obtain ⟨_,_,other,trace,valid⟩ := ok
  have eq := Option.some.inj (w.1.2.1.symm.trans (BatchCounterSeries.computed f dir a _ _ _ _ trace))
  subst other
  exact ⟨answers,base,entries,ledger,w,all,assemble _ _ _ _ _ _ trace valid w.2.1⟩

end Obligations.Audit.CreditMoneyLinked
