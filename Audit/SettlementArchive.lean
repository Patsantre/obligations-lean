import Audit.DocumentArchive
import Audit.SettlementContribution

namespace Obligations.Audit.SettlementArchive
open Consistency SettlementBook SettlementPool SettlementContribution DocumentArchive
open RecourseAllocation.Reimbursement MultipleSureties Surety PluralObligation
open PaymentSuretyBook (History Outcome)
open SettlementDocuments (Numbers)

structure Purpose (n : Nat) where
  recipient : Fin n
  sender : Option (Fin n)
  deriving DecidableEq

abbrev Doc (n : Nat) := Line (Purpose n)

variable {K P : Type} {n : Nat} [DecidableEq K] [DecidableEq P]
  (a : Assessment (History K P) Unit) (ns : Numbers)
  (ps : List (Entry (Fin n))) (cs : Fin n → Cover K P) (k : Fin n → Nat)
  (is : List (Fin n)) (xs : List (Doc n)) (horizon : Moment)

def old := SettlementDocuments.prior a ns ++ ps.map Entry.receipt

def events (ys : List (Doc n)) : List (Transfer n n) :=
  ys.map fun d => ⟨d.claim.purpose.recipient,
    d.claim.purpose.sender.getD d.claim.purpose.recipient,d.receipt.cash,d.claim.atTime⟩

def incoming (ys : List (Doc n)) (i : Fin n) :=
  MultipleSureties.total (fun d => if d.claim.purpose.recipient = i then d.receipt.cash else 0) ys

def income (i : Fin n) := incoming (batch xs horizon) i

theorem totals (ys : List (Doc n)) :
    sumMembers n (incoming ys) = SettlementDocuments.sumCash (receipts ys |>.map SettlementSeries.Receipt.cash) := by
  induction ys with
  | nil => exact (sumConstant n 0).trans (Nat.mul_zero n)
  | cons d ys ih =>
    have single : sumMembers n (fun i => if d.claim.purpose.recipient = i then d.receipt.cash else 0) =
        d.receipt.cash := by
      have h := RecourseAllocation.replaced_sum d.claim.purpose.recipient (fun _ => 0) d.receipt.cash
      simpa [sumConstant,eq_comm] using h
    change sumMembers n (fun i => (if d.claim.purpose.recipient = i then d.receipt.cash else 0) +
      incoming ys i) = d.receipt.cash + _
    rw [sum_add,single,ih]; rfl

theorem turnover (fresh : SettlementDocuments.Fresh a ns ps)
    (ok : Valid (old a ns ps) xs horizon) :
    SettlementSeries.total (receipts (batch xs horizon) ++ old a ns ps) =
      sumMembers n (income xs horizon) +
      (SettlementDocuments.sumCash (SettlementDocuments.first a ++ SettlementDocuments.second a ++
        SettlementDocuments.earlier a ++ SettlementDocuments.allocated a) + bank ps) := by
  unfold income
  rw [DocumentArchive.combined _ _ _ ok,totals]
  unfold old
  rw [SettlementDocuments.conservation _ _ _ fresh]
  simp [receipts,Function.comp_def]

theorem incoming_mono (ys : List (Doc n)) (t : Moment) (i : Fin n) :
    incoming (DocumentArchive.visible ys t) i ≤ incoming ys i := by
  induction ys with
  | nil => exact Nat.le_refl _
  | cons d ys ih =>
    unfold incoming DocumentArchive.visible at *
    rw [List.filter,total]
    split
    · rw [total]; exact Nat.add_le_add_left ih _
    · exact Nat.le_trans ih (Nat.le_add_left ..)

theorem income_mono (ok : Valid (old a ns ps) xs horizon) (t : Moment)
    (le : horizon.before t = false) (i : Fin n) :
    income xs t i ≤ income xs horizon i := by
  unfold income
  rw [← DocumentArchive.snapshot _ _ _ ok t le]
  exact incoming_mono ..

def starts := ∀ d ∈ batch xs horizon, d.claim.atTime.before a.cut = false

def startCheck := (batch xs horizon).all fun d => decide (d.claim.atTime.before a.cut = false)

theorem start_iff : startCheck a xs horizon = true ↔ starts a xs horizon := by
  simp only [startCheck,starts,List.all_eq_true,decide_eq_true_eq]

/-- Возвраты выделены в счёт зачтённых выплат текущей серии. -/
def refunds :=
  DocumentArchive.check (old a ns ps) xs horizon &&
  decide (horizon.before a.cut = false) && startCheck a xs horizon &&
  (batch xs horizon).all (fun d => decide (d.claim.purpose.sender = none)) &&
  match execute a ns ps cs is k with
  | none => false
  | some rs => allMembers fun i => decide (income xs horizon i ≤ paid rs i)

def Returns (rs : List (Row (Fin n))) :=
  ∀ t, t.before a.cut = false → horizon.before t = false →
    ∀ i, income xs t i + (paid rs i - income xs t i) = paid rs i

theorem refunds_iff (roster : Roster is) :
    refunds a ns ps cs k is xs horizon = true ↔
      Valid (old a ns ps) xs horizon ∧ horizon.before a.cut = false ∧ starts a xs horizon ∧
      (∀ d ∈ batch xs horizon, d.claim.purpose.sender = none) ∧
      ∃ o rs, Joint a ns ps cs k o rs ∧ Returns a xs horizon rs := by
  simp only [refunds,Bool.and_eq_true,DocumentArchive.check_iff,decide_eq_true_eq,start_iff,
    List.all_eq_true,and_assoc]
  constructor
  · rintro ⟨ok,dates,start,who,test⟩
    cases run : execute a ns ps cs is k with
    | none => rw [run] at test; contradiction
    | some rs =>
      obtain ⟨o,w⟩ := (SettlementPool.exact a ns ps cs is k roster rs).mp run
      rw [run] at test
      simp only [all_iff,decide_eq_true_eq] at test
      exact ⟨ok,dates,start,who,o,rs,w,fun t _ le i =>
        Nat.add_sub_of_le (Nat.le_trans (income_mono a ns ps xs horizon ok t le i) (test i))⟩
  · rintro ⟨ok,dates,start,who,o,rs,w,all⟩
    refine ⟨ok,dates,start,who,?_⟩
    rw [(SettlementPool.exact a ns ps cs is k roster rs).mpr ⟨o,w⟩]
    simp only [all_iff,decide_eq_true_eq]
    intro i
    have e := all horizon dates (by simp [Moment.before]) i
    omega

theorem refundBalance (roster : Roster is) (ok : refunds a ns ps cs k is xs horizon = true) :
    ∃ o rs, Joint a ns ps cs k o rs ∧
      ∀ t, t.before a.cut = false → horizon.before t = false →
        let f := SettlementTransfer.write cs a.cut.day (posted a o.entries) rs
        SettlementSecurity.principal f a.cut.day +
          sumMembers n (fun i => paid rs i - income xs t i) +
          sumMembers n (income xs t) = opening a o.entries := by
  obtain ⟨_,_,_,_,o,rs,w,all⟩ := (refunds_iff a ns ps cs k is xs horizon roster).mp ok
  refine ⟨o,rs,w,?_⟩
  intro t start le f
  have fits (i) : income xs t i ≤ paid rs i := by
    have e := all t start le i
    omega
  have eq := (SettlementTransfer.conserved cs a ns ps k o rs is roster w).2
  rw [grouped is roster rs] at eq
  rw [Nat.add_assoc,RecourseAllocation.sum_remainder _ _ fits,paid_total]
  exact eq

def returns (i : Fin n) :=
  (batch xs horizon).filterMap fun d =>
    if d.claim.purpose.recipient = i then
      some (⟨d.claim.atTime.day,d.receipt.cash⟩ : RecipientPayment.AmountOnDay)
    else none

theorem returns_total (i : Fin n) :
    Security.totalBy (returns xs horizon i) horizon.day = income xs horizon i := by
  have all (d) (m : d ∈ batch xs horizon) : d.claim.atTime.day ≤ horizon.day := by
    have raw (ys : List (Doc n)) (x) (hx : x ∈ unique ys) : x ∈ ys := by
      induction ys with
      | nil => cases hx
      | cons p ps ih =>
        rw [unique] at hx
        split at hx
        · exact .tail _ (ih hx)
        · rcases List.mem_cons.mp hx with rfl | h
          · exact .head _
          · exact .tail _ (ih h)
    have h := ((visible_iff ..).mp (raw _ d m)).2
    simp [Moment.before] at h
    omega
  unfold returns income
  generalize batch xs horizon = ys at *
  suffices ∀ z, List.foldl (fun (v : Nat) (r : RecipientPayment.AmountOnDay) =>
      if r.day ≤ horizon.day then v + r.amount else v) z
      (ys.filterMap fun d => if d.claim.purpose.recipient = i then
        some (⟨d.claim.atTime.day,d.receipt.cash⟩ : RecipientPayment.AmountOnDay) else none) =
      z + incoming ys i by exact (this 0).trans (Nat.zero_add _)
  induction ys with
  | nil => intro z; rfl
  | cons d ys ih =>
    intro z
    have tail := ih (fun x hx => all x (.tail _ hx))
    have day := all d (.head _)
    by_cases who : d.claim.purpose.recipient = i
    · simp [List.filterMap,who,List.foldl,day,tail,incoming,total,Nat.add_assoc] at *
    · simp [List.filterMap,who,tail,incoming,total] at *

theorem event_projection (ys : List (Doc n)) (t : Moment) :
    atCut (events (DocumentArchive.visible ys t)) t = atCut (events ys) t := by
  funext i j
  induction ys with
  | nil => rfl
  | cons d ys ih =>
    unfold DocumentArchive.visible events at *
    cases h : t.before d.claim.atTime <;>
      simp only [List.filter,h,Bool.not_false,Bool.not_true,if_true,Bool.false_eq_true,
        if_false,List.map_cons,atCut,List.foldr,Bool.false_and] at * <;> rw [ih]

theorem sameEvents (ok : Valid (old a ns ps) xs horizon) (t : Moment)
    (le : horizon.before t = false) :
    atCut (events (batch xs t)) t = atCut (events (batch xs horizon)) t := by
  rw [← DocumentArchive.snapshot _ _ _ ok t le,event_projection]

def internal (shares : Fin n → Nat) :=
  DocumentArchive.check (old a ns ps) xs horizon &&
  (batch xs horizon).all (fun d => d.claim.purpose.sender.isSome) &&
  through a ns ps cs k .joint shares is (events (batch xs horizon)) horizon

theorem internal_iff (roster : Roster is) (shares : Fin n → Nat) :
    internal a ns ps cs k is xs horizon shares = true ↔
      Valid (old a ns ps) xs horizon ∧
      (∀ d ∈ batch xs horizon, d.claim.purpose.sender.isSome = true) ∧
      horizon.before a.cut = false ∧ starts a xs horizon ∧
      participants a cs ∧ ∃ o lines, Joint a ns ps cs k o lines ∧
        whole a cs k o.entries ∧
        let acc := account (opening a o.entries) lines
        acc.external.remaining = 0 ∧
        ∃ d : Division n (sumMembers n acc.outlay), d.amount = shares ∧
          ∃ p : CoSuretyAllocation.Settlement acc d,
            ∀ t, t.before a.cut = false → horizon.before t = false →
            ∀ i j, atCut (events (batch xs t)) t i j ≤ p.amount i j := by
  rw [internal,Bool.and_eq_true,Bool.and_eq_true,DocumentArchive.check_iff,List.all_eq_true,
    through_iff _ _ _ _ _ _ _ _ _ _ roster]
  constructor
  · rintro ⟨⟨valid,who⟩,le,early,people,o,rs,w,full,_,closed,d,eq,p,cap⟩
    refine ⟨valid,who,le,fun x hx => early _ (List.mem_map.mpr ⟨x,hx,rfl⟩),
      people,o,rs,w,full,closed,d,eq,p,?_⟩
    intro t start endAt i j
    rw [sameEvents a ns ps xs horizon valid t endAt]
    have h := cap t start endAt i j
    omega
  · rintro ⟨valid,who,le,early,people,o,rs,w,full,closed,d,eq,p,cap⟩
    refine ⟨⟨valid,who⟩,le,?_,people,o,rs,w,full,rfl,closed,d,eq,p,?_⟩
    · intro e he
      obtain ⟨x,hx,rfl⟩ := List.mem_map.mp he
      exact early x hx
    · intro t start endAt i j
      rw [← sameEvents a ns ps xs horizon valid t endAt]
      exact Nat.add_sub_of_le (cap t start endAt i j)

/-- Сверка возвратов, отнесённых к новой серии, с фактическим журналом
поручителя. Прежние возвраты вычитаются отдельно. -/
theorem recovery (roster : Roster is) (ok : refunds a ns ps cs k is xs horizon = true) :
    ∃ o rs, Joint a ns ps cs k o rs ∧
      ∀ t, t.before a.cut = false → horizon.before t = false →
      ∀ (i : Fin n) (earlier : List RecipientPayment.AmountOnDay) (due : Nat),
        let f := posted a o.entries
        let prior := SettlementTransfer.view cs f i earlier
        let updated := SettlementTransfer.view cs (SettlementTransfer.write cs a.cut.day f rs)
          i (earlier ++ returns xs t i)
        Security.totalBy earlier t.day ≤ prior.paid t.day →
        updated.unreimbursed t.day = prior.unreimbursed t.day + (paid rs i - income xs t i) ∧
        updated.againstDebtor t.day due (.originalTerms 0) =
          .ok (Money.paymentDuty f.loan.debtor (cs i).terms.surety id
            (if due ≤ t.day then prior.unreimbursed t.day + (paid rs i - income xs t i) else 0)) := by
  obtain ⟨_,_,_,_,o,rs,w,all⟩ := (refunds_iff a ns ps cs k is xs horizon roster).mp ok
  refine ⟨o,rs,w,?_⟩
  intro t start le i earlier due f prior updated prev
  have day : a.cut.day ≤ t.day := by simp [Moment.before] at start; omega
  have cap := all t start le i
  have lim := w.2.2.1
  have credited : updated.paid t.day = prior.paid t.day + paid rs i :=
    SettlementTransfer.attributedThrough cs a.cut.day t.day day (fun j => (lim j).2.2)
      f rs i (earlier ++ returns xs t i)
  have joined (ys : List RecipientPayment.AmountOnDay) :
      Security.totalBy (earlier ++ ys) t.day = Security.totalBy earlier t.day + Security.totalBy ys t.day := by
    let step := fun (x : Nat) (r : RecipientPayment.AmountOnDay) =>
      if r.day ≤ t.day then x + r.amount else x
    have shift (zs : List RecipientPayment.AmountOnDay) (x y : Nat) :
        zs.foldl step (x+y) = x + zs.foldl step y := by
      induction zs generalizing y with
      | nil => rfl
      | cons r zs ih =>
        rw [List.foldl,List.foldl,← ih]
        simp [step,Nat.add_assoc]
        split <;> rfl
    unfold Security.totalBy
    rw [List.foldl_append]
    exact shift ys (Security.totalBy earlier t.day) 0
  have net : updated.unreimbursed t.day = prior.unreimbursed t.day + (paid rs i - income xs t i) := by
    change updated.paid t.day - Security.totalBy (earlier ++ returns xs t i) t.day =
      prior.paid t.day - Security.totalBy earlier t.day + _
    rw [credited,joined,returns_total]
    omega
  have contract := PaymentSuretyHearing.collectible_bounds {f with terms := (cs i).terms}
    a.cut.day (cs i).demand (cs i).hearing (cs i).bounds.collectible (lim i).2.1
  have same : updated.loan = f.loan := SettlementTransfer.sameLoan cs _ _ _
  refine ⟨net,?_⟩
  rw [RecoveryFile.principalAgainstDebtor updated t.day due contract.1
    (by rw [same]; exact contract.2.1),same,net]
  rfl

end Obligations.Audit.SettlementArchive
