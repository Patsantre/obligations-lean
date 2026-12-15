import Audit.FormationBalance

namespace Obligations.Audit.FormationTransfer
open Formation FormationCheck CreditMoneyCatalog CreditMoneyLife
open CreditMoneyLifeSeries (Results run computed)
open CreditMoneyRegistry (Reading)
open Surety (Moment)
open ClaimTransfer.Future
variable {P : Type} [DecidableEq P]

private def byDate : Option Moment → Clock String
  | none => .onAvailability
  | some t => .notBefore t

def ready (o : Origin P) (u : TermsFor P) (t : Moment) : Bool :=
  !(u.entries.register.completeThrough.before t) &&
  decide (o.target.creditor = u.deal.assignor) &&
  u.deal.description.covers (right o u) &&
  decide (u.deal.description.selection = .each) &&
  decide (u.deal.statute = none) && decide (u.deal.clock = byDate u.deferred)

theorem ready_iff (o : Origin P) (u : TermsFor P) (t : Moment) :
    ready o u t = true ↔ supported o u t := by
  change _ ↔ t.before t = false ∧ u.entries.register.completeThrough.before t = false ∧
    o.arose.before o.arose = false ∧ o.target.creditor = u.deal.assignor ∧
    u.deal.description.covers (right o u) = true ∧ u.deal.description.selection = .each ∧
    u.deal.statute = none ∧ u.deal.clock = byDate u.deferred
  have self (m : Moment) : m.before m = false := by simp [Surety.Moment.before]
  simp [ready,self,and_assoc]

structure Link (P : Type) where
  origin : Origin P
  terms : TermsFor P

def row (l : Link P) : State l.origin.target → Bool
  | .live v r => ready l.origin l.terms v.frame.time &&
    (reconcile l.origin l.terms v.frame.time (r ()).due).isSome
  | _ => true

def audit (os : Sources P) (s : Reading) (xs : List (Slice P)) (l : Link P) :=
  decide (l.origin ∈ os) &&
    match run s none (State.waiting (k := l.origin.target)) xs with
    | none => false
    | some states => states.all (row l)

def linked (os : Sources P) (xs : List (Slice P)) (out : Results xs) (l : Link P) :=
  ∃ mem : l.origin.target ∈ keys xs, only os l.origin.target l.origin ∧
    ∀ v r, State.live v r ∈ out ⟨l.origin.target,mem⟩ →
      established l.origin v.frame.time v.frame.time ∧ supported l.origin l.terms v.frame.time ∧
      ∃ x, agrees l.origin l.terms v.frame.time (r ()).due x

theorem audit_iff (os : Sources P) (s : Reading) (xs : List (Slice P)) (out : Results xs)
    (h : FormationHistory.joint os s xs out) (l : Link P) :
    audit os s xs l = true ↔ linked os xs out l := by
  rw [audit,Bool.and_eq_true,decide_eq_true_eq]
  constructor
  · rintro ⟨mem,all⟩
    have m := h.2.1 _ mem
    let i : Index (keys xs) := ⟨l.origin.target,m⟩
    obtain ⟨_,_,_,o,src,_⟩ := h.2.2 i.val m
    have same := src.2.2 _ mem rfl
    subst o
    rw [(computed ..).mpr (h.1.2 i)] at all
    change (out i).all (row l) = true at all
    refine ⟨m,src,?_⟩
    intro v r live
    obtain ⟨z,one,proof⟩ := FormationTimeline.origin _ _ _ _ h i v r live
    have eq := one.2.2 _ mem rfl
    subst z
    have both := Bool.and_eq_true _ _ |>.mp (List.all_eq_true.mp all _ live)
    have ok := (ready_iff ..).mp both.1
    obtain ⟨x,e⟩ := Option.isSome_iff_exists.mp both.2
    exact ⟨proof,ok,x,(exact _ _ _ _ _ ok).mp e⟩
  rintro ⟨m,src,f⟩
  let i : Index (keys xs) := ⟨l.origin.target,m⟩
  refine ⟨src.1,?_⟩
  rw [(computed ..).mpr (h.1.2 i)]
  apply List.all_eq_true.mpr
  intro state live
  cases state with
  | waiting | archived => rfl
  | live v r =>
    obtain ⟨_,ok,x,a⟩ := f v r live
    simp [row,(ready_iff ..).mpr ok,(exact _ _ _ _ _ ok).mpr a]

/-- Для повторной уступки одного права нужен отдельный разбор очередности. -/
def distinctSources : List (Link P) → Bool
  | [] => true
  | x::xs => xs.all (fun y => decide (x.origin.target ≠ y.origin.target)) && distinctSources xs

theorem single (ls : List (Link P)) (h : distinctSources ls = true)
    (a b : Link P) (ma : a ∈ ls) (mb : b ∈ ls) (eq : a.origin.target = b.origin.target) :
    a = b := by
  induction ls with
  | nil => cases ma
  | cons l ls ih =>
    rw [distinctSources,Bool.and_eq_true,List.all_eq_true] at h
    rcases List.mem_cons.mp ma with rfl|a'
    · rcases List.mem_cons.mp mb with rfl|b'
      · rfl
      exact False.elim (of_decide_eq_true (h.1 _ b') eq)
    rcases List.mem_cons.mp mb with rfl|b'
    · exact False.elim (of_decide_eq_true (h.1 _ a') eq.symm)
    exact ih h.2 a' b'

def check (os : Sources P) (s : Reading) (xs : List (Slice P)) (ls : List (Link P)) :=
  distinctSources ls && (FormationHistory.check os s xs && ls.all (audit os s xs))

theorem joint (os : Sources P) (s : Reading) (xs : List (Slice P)) (ls : List (Link P)) :
    check os s xs ls = true ↔
      distinctSources ls = true ∧ ∃ out, (∀ d, FormationCase.consistent os s xs d out (FormationCase.answer d)) ∧
        ∀ l ∈ ls, linked os xs out l := by
  rw [check,Bool.and_eq_true,Bool.and_eq_true,List.all_eq_true,FormationHistory.exact]
  apply and_congr_right
  intro _
  constructor
  · rintro ⟨⟨out,h⟩,all⟩
    exact ⟨out,fun d => FormationCase.assemble _ _ _ d _ h,
      fun l m => (audit_iff _ _ _ _ h l).mp (all l m)⟩
  rintro ⟨out,h,all⟩
  have good := (h (fun _ _ => ⟨⟨False,False,False⟩,none⟩)).1
  exact ⟨⟨out,good⟩,fun l m => (audit_iff _ _ _ _ good l).mpr (all l m)⟩

end Obligations.Audit.FormationTransfer
