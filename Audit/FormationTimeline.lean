import Audit.FormationClaims

namespace Obligations.Audit.FormationTimeline
open Formation FormationCheck FormationHistory CreditMoneyCatalog CreditMoneyLife
open CreditMoneyLifeSeries (path chronological later Results)
open CreditMoneyComplete (raw found)
open CreditMoneyRegistry (Reading)
open Surety
variable {P : Type} [DecidableEq P] {k : Key P}

theorem visible (o : Origin P) (t u : Moment) (h : established o t t)
    (le : u.before t = false) : established o u u := by
  obtain ⟨g,f,a,_,p,q⟩ := h
  have keep (e : ClaimTransfer.Statutory.Evidence) (ok : e.atTime t = some true) :
      e.atTime u = some true := by
    cases e with
    | pending => contradiction
    | decided b d =>
      simp [ClaimTransfer.Statutory.Evidence.atTime] at ok ⊢
      simp [Moment.before] at ok le ⊢
      split at ok
      · contradiction
      split
      · omega
      exact ok
  refine ⟨g,f,?_,by simp [Moment.before],keep _ p,keep _ q⟩
  simp [Moment.before] at a le ⊢
  omega

theorem ordered (t : Moment) (xs : List (Slice P)) (ok : chronological (some t) xs = true)
    (y : Slice P) (m : y ∈ xs) : t.before y.time = true := by
  induction xs generalizing t with
  | nil => contradiction
  | cons z zs ih =>
    rw [chronological,Bool.and_eq_true] at ok
    have le : t.before z.time = true := ok.1
    rcases List.mem_cons.mp m with rfl|e
    · exact le
    have lt := ih _ ok.2 e
    simp [Moment.before] at le lt ⊢
    omega

theorem earliest (k : Key P) (prev : Option Moment) (xs : List (Slice P))
    (ok : chronological prev xs = true) (t : Option Moment) (x : Slice P)
    (first : firstUse k prev xs = some (t,x)) (y : Slice P) (m : y ∈ xs)
    (ref : k ∈ references y.book y.posts) : y.time.before x.time = false := by
  induction xs generalizing prev with
  | nil => contradiction
  | cons z zs ih =>
    rw [chronological,Bool.and_eq_true] at ok
    rw [firstUse] at first
    split at first
    · cases first
      rcases List.mem_cons.mp m with rfl|e
      · simp [Moment.before]
      have lt := ordered _ _ ok.2 y e
      simp [Moment.before] at lt ⊢
      omega
    rcases List.mem_cons.mp m with rfl|e
    · contradiction
    exact ih _ ok.2 first e

theorem occurs (s : Reading) (prev : Option Moment) (p : State k)
    (xs : List (Slice P)) (qs : List (State k)) (h : path s prev p xs qs)
    (v : Single k) (r : CreditMoneySeries.Report Unit) (m : State.live v r ∈ qs) :
    raw v ∈ xs := by
  induction xs generalizing prev p qs with
  | nil => cases qs <;> contradiction
  | cons x xs ih =>
    cases qs with
    | nil => contradiction
    | cons q qs =>
      rw [path] at h
      rcases List.mem_cons.mp m with e|tail
      · subst q
        rcases h.1 with ⟨_,quietly⟩|⟨entry,a⟩
        · cases p <;> contradiction
        cases prev with
        | none =>
          change State.live v r = State.live _ _ at a
          cases a
          exact .head _
        | some t =>
          obtain ⟨_,_,_,_,_,e⟩ := a
          cases e
          exact .head _
      exact .tail _ (ih _ _ _ h.2 tail)

theorem origin (os : Sources P) (s : Reading) (xs : List (Slice P)) (out : Results xs)
    (h : joint os s xs out) (i : Index (keys xs)) (v : Single i.val)
    (r : CreditMoneySeries.Report Unit) (m : State.live v r ∈ out i) :
    ∃ o, only os i.val o ∧ established o v.frame.time v.frame.time := by
  obtain ⟨t,x,first,o,src,e,proof⟩ := h.2.2 i.val i.property
  have mem := occurs _ _ _ _ _ (h.1.2 i) v r m
  have ref := found (raw v) (v.frame.rows ())
  rw [v.frame.same] at ref
  exact ⟨o,src,visible o x.time _ proof.1 (earliest _ _ _ h.1.1 _ _ first _ mem ref)⟩

end Obligations.Audit.FormationTimeline
