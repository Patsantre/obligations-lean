import Audit.BookDepositJournal
import Audit.PluralConsistency
import Audit.RecourseConsistency

namespace Obligations.Audit.BookCoDebtors
open Consistency Composition PluralObligation PluralConsistency
open Surety (Moment)
variable {P : Type} {n : Nat}

/-- Реконструкция после среза. В состав должников по остатку входит покупатель.
Участники, основание режима и внутренние доли заданы извне. -/
structure Extension (l : BookDeposit.Ledger P) (o : BookDeposit.Totals) (n : Nat) where
  positive : 0 < o.due
  parties : Parties P n
  buyer : Fin n
  same : parties.member buyer = l.buyer
  seller : parties.opposite = l.seller
  shares : Division n o.due
  grounds : Grounds
  payer : Fin n
  tender : Nat
  facts : Fin n → SeveralDebtors.ClaimFacts
  defence : Prop

variable {l : BookDeposit.Ledger P} {o : BookDeposit.Totals} (x : Extension l o n)

def atStep (l : BookDeposit.Ledger P) (k : Nat) : Moment :=
  BookDeposit.stamp l (6+l.plan.instructions.length+k)

def solidAt (k : Nat) : Assessment (History n) Unit :=
  ⟨⟨x.parties.multiple,o.due,x.grounds,[(atStep l 0,.demand x.buyer o.due),
    (atStep l 1,.judgment x.buyer o.due),(atStep l 2,.satisfied x.payer (min x.tender o.due))],
    x.facts,x.defence⟩,atStep l k,atStep l k,()⟩

def divided : Assessment (SeveralHistory n) Unit :=
  ⟨⟨x.parties.multiple,o.due,x.shares,x.grounds,x.payer,atStep l 2,x.tender⟩,
    atStep l 2,atStep l 2,()⟩

def internal : Assessment (RecourseConsistency.History P n o.due) Unit :=
  ⟨⟨x.parties,x.shares,x.payer,atStep l 2,.ordinary,fun _ => 0⟩,
    atStep l 2,atStep l 2,()⟩

def credited := min x.tender (if x.grounds.regime = .solidary then o.due else x.shares.amount x.payer)
def remaining := o.due - credited x

def recourseLaw (balance : Nat) :=
  ∃ r, Witness RecourseConsistency.model (internal x) r ∧
    r.externalBalance = balance ∧ r.payer = x.parties.member x.payer ∧
    r.member = x.parties.member ∧
    (∀ i, r.internalBalance i = some (if i = x.payer then 0 else x.shares.amount i)) ∧
    sumMembers n (fun i => (r.internalBalance i).getD 0) + x.shares.amount x.payer = o.due

def solidLaw (balance : Nat) :=
  (∃ pre, Witness solidary (solidAt x 1) pre ∧ pre.balance = o.due) ∧
  ∃ post, Witness solidary (solidAt x 2) post ∧ post.balance = balance ∧
    (∀ i amount, post.passes i amount ↔ 0 < amount ∧ amount ≤ balance ∧
      ¬ x.defence ∧ (x.facts i).valid ∧ ¬ ((x.facts i).periodExpired ∧ (x.facts i).limitationPleaded)) ∧
    (balance = 0 → recourseLaw x balance)

def severalLaw (balance : Nat) :=
  ∃ b, Witness several (divided x) b ∧ sumMembers n b = balance ∧
    ∀ i, b i = x.shares.amount i - (if i = x.payer then x.tender else 0)

def law (balance : Nat) :=
  if x.grounds.regime = .solidary then solidLaw x balance else severalLaw x balance

private theorem debit {n : Nat} (values : Fin n → Nat) (i : Fin n) (a : Nat) :
    sumMembers n (fun j => values j - (if j = i then a else 0)) + min a (values i) =
    sumMembers n values := by
  induction n with
  | zero => exact Fin.elim0 i
  | succ n ih =>
    refine Fin.cases ?_ (fun j => ?_) i
    · simp [sumMembers,Fin.succ_ne_zero]
      omega
    · have eq := ih (fun k => values k.succ) j
      simp [sumMembers,Ne.symm (Fin.succ_ne_zero j),Nat.add_assoc,eq]

private theorem clock (m : Moment) : m.before m = false := by simp [Moment.before]

private theorem internal_read : recourseLaw x 0 := by
  obtain ⟨r,w⟩ := RecourseConsistency.recourse_realizable (internal x) ⟨clock _,clock _⟩
  obtain ⟨zero,payer,members,each,total⟩ := w.1
  refine ⟨r,w,zero,payer,members,?_,?_⟩
  · intro i
    rw [each,RecourseConsistency.scheduled_eq]
    by_cases same : i = x.payer <;> simp [internal,Recourse.Recovery.gross,same]
  · have eq := total rfl
    simp only [show r.internalBalance = _ from funext each]
    simpa [internal] using eq

private theorem before_step (i j : Nat) :
    (atStep l i).before (atStep l j) = decide (i < j) := by
  simp [Moment.before,atStep,BookDeposit.stamp,Nat.add_lt_add_iff_left]

private theorem pre_read (valid : applicable x.grounds) :
    ∃ pre, Witness solidary (solidAt x 1) pre ∧ pre.balance = o.due := by
  obtain ⟨pre,w⟩ := solidary_realizable (solidAt x 1) ⟨clock _,valid⟩
  refine ⟨pre,w,?_⟩
  rw [w.1.2.1]
  simp [eventsAt,solidAt,before_step,cash,List.filter]

private theorem post_read {post : Outcome n} (w : Witness solidary (solidAt x 2) post) :
    post.balance = o.due - min x.tender o.due := by
  rw [w.1.2.1]
  simp [eventsAt,solidAt,before_step,cash,List.filter]


private theorem shares_read {b : Fin n → Nat} (w : Witness several (divided x) b) :
    (∀ i, b i = x.shares.amount i - (if i = x.payer then x.tender else 0)) ∧
    sumMembers n b + min x.tender (x.shares.amount x.payer) = o.due := by
  have each : ∀ i, b i = x.shares.amount i - (if i = x.payer then x.tender else 0) := by
    intro i
    simpa [divided,clock] using w.1.2 i
  have ident : b = fun i => x.shares.amount i - (if i = x.payer then x.tender else 0) := funext each
  exact ⟨each,by rw [ident,debit,x.shares.covers]⟩

theorem exact_result (balance : Nat) :
    law x balance ↔ balance = remaining x ∧ balance + credited x = o.due := by
  unfold law remaining credited
  split
  · rename_i regime
    have valid := (solidary_iff _).mp regime
    constructor
    · rintro ⟨_,post,w,rfl,_⟩
      have eq := post_read x w
      exact ⟨eq,by omega⟩
    · rintro ⟨rfl,_⟩
      obtain ⟨post,w⟩ := solidary_realizable (solidAt x 2) ⟨clock _,valid⟩
      have eq := post_read x w
      refine ⟨pre_read x valid,post,w,eq,?_,?_⟩
      · rw [← eq]; exact w.1.2.2
      · intro paid
        rw [paid]
        exact internal_read x
  · rename_i regime
    constructor
    · rintro ⟨b,w,rfl,_⟩
      have eq := (shares_read x w).2
      exact ⟨by omega,eq⟩
    · rintro ⟨rfl,_⟩
      obtain ⟨b,w⟩ := several_realizable (divided x)
        ⟨clock _,fun h => regime ((solidary_iff _).mpr h)⟩
      obtain ⟨each,eq⟩ := shares_read x w
      exact ⟨b,w,by omega,each⟩

theorem realize : law x (remaining x) := by
  apply (exact_result _ _).mpr
  refine ⟨rfl,?_⟩
  have cap := debit x.shares.amount x.payer x.tender
  rw [x.shares.covers] at cap
  unfold remaining credited
  split <;> omega

/-- При полном погашении внешний счёт § 22 совпадает со всем счётом
после исполнения, включая запись о плательщике. -/
theorem full_post (solid : x.grounds.regime = .solidary) (paid : law x 0) :
    ledger (solidAt x 2).history (atStep l 2) =
      (Account.start (.solidaryDebtors (n := n) (face := o.due))).post x.payer o.due ∧
    recourseLaw x 0 := by
  have cap := ((exact_result x 0).mp paid).2
  simp [credited,solid] at cap
  unfold law at paid
  rw [if_pos solid] at paid
  obtain ⟨_,_,_,_,_,settle⟩ := paid
  refine ⟨?_,settle rfl⟩
  have eq : min x.tender o.due = o.due := by omega
  simp [ledger,eventsAt,solidAt,List.filter,before_step,Account.afterEvent,eq]

end Obligations.Audit.BookCoDebtors
