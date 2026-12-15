import Audit.SellerDays

namespace Obligations.Audit.SellerCheck
open ClaimTransfer Bargain Consistency RecipientPayment PaymentAllocation FundedSeries SellerDays
open NoticeScenarios NoticeCopies NoticeCalendar
open Surety (Moment)
variable {D K P I Q R : Type} {s : Sales K P I} {t : Tender s}
variable [DecidableEq D] [DecidableEq K] [DecidableEq P]

def delivery (cut : Moment) (x y : Notice K P) : Bool :=
  if x.delivery = .unproved then
    match y.delivery with
    | .notDelivered => decide (y = {x with delivery := .notDelivered})
    | .received d => !d.before x.sent && !cut.before d && decide (y = {x with delivery := .received d})
    | _ => false
  else decide (y = x)

def complete (cut : Moment) : List (Notice K P) → List (Notice K P) → Bool
  | [],[] => true
  | x::xs,y::ys => delivery cut x y && complete cut xs ys
  | _,_ => false

theorem complete_iff (cut : Moment) (ns xs : List (Notice K P)) :
    complete cut ns xs = true ↔ Completion cut ns xs := by
  constructor
  · induction ns generalizing xs with
    | nil => cases xs <;> first | exact fun _ => .nil | intro h; contradiction
    | cons x ns ih =>
      cases xs with
      | nil => intro h; contradiction
      | cons y ys =>
        simp only [complete,Bool.and_eq_true,delivery]
        rintro ⟨step,rest⟩
        split at step
        · cases dy : y.delivery <;> simp only [dy,Bool.and_eq_true,Bool.not_eq_true',decide_eq_true_eq] at step
          all_goals first
            | contradiction
            | obtain ⟨⟨a,b⟩,rfl⟩ := step; exact .delivered (by assumption) a b (ih _ rest)
            | subst y; exact .missing (by assumption) (ih _ rest)
        · rw [decide_eq_true_eq] at step
          subst y; exact .fixed (by assumption) (ih _ rest)
  · intro h
    induction h with
    | nil => rfl
    | fixed e _ tail => simp [complete,delivery,e,tail]
    | missing e _ tail => simp [complete,delivery,e,tail]
    | delivered e l u _ tail => simp [complete,delivery,e,l,u,tail]

def succeeds {α β : Type} : Except α β → Bool
  | .error _ => false
  | .ok _ => true

theorem success {α β : Type} (x : Except α β) : succeeds x = true ↔ ∃ y, x = .ok y := by
  cases x <;> simp [succeeds]

private def both {A B C E : Type} (x : Except E A) (f : A → Except B C) :=
  match x with
  | .error _ => false
  | .ok z => succeeds (f z)

private theorem pair {A B C E : Type} (x : Except E A) (f : A → Except B C) :
    both x f = true ↔ ∃ z out, x = .ok z ∧ f z = .ok out := by
  cases x <;> simp [both,success]

variable (h : ThirdPartyClaims.History t Q R) (r : Register D K P)
variable (ev : List (Attribution K P)) (xs : FundedApplications.Input K P)

def checkAt (stamp : Moment) : Bool :=
  let b := book h r
  let c := (atDate b xs stamp).history.series
  SeriesOpening.check b.series stamp && (!r.through.before stamp &&
    succeeds (c.adviceAt stamp) && succeeds (Defences.originalNoticeLists c stamp r.evidence)) &&
    both (TurnoverCalendar.ledger b xs stamp) (fun z => PairTurnover.compute b.series.base z ev r.through)

def every (p : Nat → Bool) : Nat → Bool
  | 0 => p 0
  | n+1 => p (n+1) && every p n

theorem every_iff (p : Nat → Bool) (n : Nat) :
    every p n = true ↔ ∀ k, k ≤ n → p k = true := by
  induction n with
  | zero => simp [every]
  | succ n ih =>
    rw [every,Bool.and_eq_true,ih]
    constructor
    · rintro ⟨last,rest⟩ k le
      by_cases e : k = n+1
      · exact e.symm ▸ last
      · exact rest k (by omega)
    · exact fun all => ⟨all _ (Nat.le_refl _),fun k le => all k (by omega)⟩

def ready :=
  FundedCalendar.starts h r [] &&
  EvidenceCopies.check (r.copies.map encode) &&
  complete r.through (letters r.copies) xs &&
  every (fun n => if ok : openingDay h r ≤ n ∧ n ≤ r.through.day
    then checkAt h r ev xs (cutoff h r ⟨n,ok⟩) else true) r.through.day

theorem ready_iff :
    ready h r ev xs = true ↔ FundedApplications.domain h r ev (cutoff h r) (input r xs) := by
  let b := book h r
  have check (j : Day h r) :
      checkAt h r ev xs (cutoff h r j) = true ↔
      SeriesOpening.Begins b.series (cutoff h r j) ∧
      NoticeJudgment.model.admissible (atDate b xs (cutoff h r j)) ∧
      ∃ z out, TurnoverCalendar.ledger b xs (cutoff h r j) = .ok z ∧
        PairTurnover.compute b.series.base z ev r.through = .ok out := by
    simp only [checkAt,Bool.and_eq_true,Bool.not_eq_true',SeriesOpening.checked,success,and_assoc]
    rw [pair _ (fun z => PairTurnover.compute (book h r).series.base z ev r.through)]
    simp only [NoticeJudgment.model,and_assoc]
    rfl
  have clean : Clean b ↔ EvidenceCopies.Coherent (r.copies.map encode) :=
    ⟨And.right,fun e => ⟨rfl,e⟩⟩
  simp only [ready,Bool.and_eq_true,FundedCalendar.starts_iff,EvidenceCopies.check_exact,complete_iff,
    every_iff,List.not_mem_nil,false_implies,implies_true,and_true]
  constructor
  · rintro ⟨⟨⟨ok,coh⟩,done⟩,all⟩
    refine ⟨rfl,rfl,ok,clean.mpr coh,done,fun j => (check j).mp ?_⟩
    simpa only [dif_pos j.property] using all j.val j.property.2
  · rintro ⟨_,_,ok,coh,done,all⟩
    refine ⟨⟨⟨ok,clean.mp coh⟩,done⟩,?_⟩
    intro k _
    split
    · exact (check _).mpr (all _)
    · rfl

end Obligations.Audit.SellerCheck
