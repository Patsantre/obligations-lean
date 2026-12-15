import Audit.BookDepositCutsInverse
namespace Obligations.Audit.BookDepositCuts
open BookLodgeTrace BookLodging Deposit BookCreditorCuts
open SolidaryCreditors BookPriorityClaim
open PluralObligation BookMatrix
open BookNamedBond (Scenario consistent)
open BookPrioritySheet BookChoiceGroups BookRemedies BookFill
open PersonalLiquidationConsistency (Sequence)
open PartialPerformanceConsistency
open BookFill.ChargeTests BookSuretyPayment ParagraphSources Paragraphs
set_option maxHeartbeats 5000000
set_option maxRecDepth 8192
set_option quotPrecheck false
variable (part objected intact yes : Bool) (seq : Sequence) (delta : Int)
variable (f : BookRemedies.File) (g : Option Pick) (a : Account) (m : Menu)
variable (mail : BookChoiceGroups.Mail) (gs : Grants)
variable {n : Nat} (x : BookSharedMatrix.Entry 1 n) (xs : List (BookSharedMatrix.Entry 1 n))
variable (detail : Bool) (prices : BookCostRegister.Prices) (limit : BookActRegister.Horizon)
variable (i : Option Nat) (day : Nat) (r : Vector 1) (t : SolidaryCreditors.Terms n)
variable (pool : List (SolidaryCreditors.Demand n)) (primary priority : Log n)
variable (j : Fin n) (file : BookLodgeTrace.File)

def received (doc : BookLodgeTrace.File) (receiver k : Fin n) :=
  if seen doc.events doc.asOf .payCreditor = true ∧ k = receiver then doc.principal else 0

def shared :=
  BookSharedMatrix.branch part objected intact yes seq delta f g a m mail gs x xs detail prices limit i day r .several .solidary ∧
  (∃ ds, joint t pool primary priority ds ∧ direction t ds day = .competing) ∧
  file.lodged = day ∧ 0 < file.principal ∧ file.principal ≤ sumMembers 1 r ∧
  (∀ w ∈ x :: xs, ∀ k, w.paid 0 k = received file j k) ∧ sound file

def check :=
  BookSharedMatrix.qualify delta f g a m mail gs x xs detail prices limit i day r .several .solidary &&
  (probe t pool primary priority false day .competing &&
    (decide (file.lodged = day ∧ 0 < file.principal ∧ file.principal ≤ sumMembers 1 r) &&
    (((x :: xs).all fun w => BookSharedMatrix.every n fun k =>
      decide (w.paid 0 k = received file j k)) && admitted file)))

local notation "Sheet" => shared part objected intact yes seq delta f g a m mail gs x xs detail prices limit i day r t pool primary priority j file
local notation "Run" => check delta f g a m mail gs x xs detail prices limit i day r t pool primary priority j file

theorem decision105 : Run = true ↔ Sheet := by
  simp only [check,Bool.and_eq_true,BookSharedMatrix.qualify105 part objected intact yes seq,
    probeExact,BookCreditorCuts.date,Bool.false_eq_true,if_false,decide_eq_true_eq,
    List.all_eq_true,BookSharedMatrix.everyExact,soundExact,shared,and_assoc]

theorem blocked105 (o : Obstacles) (b : file.basis = .legal o)
    (no : o.cannotPerformBecauseOfFactsBelow = false) : ¬ Sheet :=
  fun h => noGround file o b no h.2.2.2.2.2.2

theorem conflict105 (h : Sheet) :
    ∃ ds, joint t pool primary priority ds ∧
      (∀ k, ¬ BookCreditorCuts.direct t false day k ds) ∧
      (∀ k, BookCreditorCuts.direct t true day k ds ↔ firstRoute t ds day = .one k) := by
  obtain ⟨ds,u,v⟩ := h.2.1
  have z (k : Fin n) : ¬ BookCreditorCuts.direct t false day k ds := by
    simp [BookCreditorCuts.direct,BookCreditorCuts.date,v]
  refine ⟨ds,u,z,fun k => ?_⟩
  simpa [v,z] using BookCreditorCuts.gap t day k ds

theorem balance105 (h : Sheet) (w : BookSharedMatrix.Entry 1 n) (mem : w ∈ x :: xs) :
    ∃ q, calculate file = some q ∧ ∃ cap : q.principal ≤
      (BookCreditorCuts.start n (sumMembers 1 r)).remaining,
      (∀ now, q.groupPosition (BookCreditorCuts.start n (sumMembers 1 r)) cap now j =
        (w.branch.2.amount - amount file now,
          if seen file.events now .payCreditor then some ⟨j,file.principal⟩ else none)) ∧
      (∀ k, first (fun now => file.lodged ≤ now ∧ q.credited now = 0) k ↔
        (k,Event.refundDebtor) ∈ file.events) ∧
      (∀ k, first (fun now => (q.groupPosition (BookCreditorCuts.start n (sumMembers 1 r)) cap now j).2.isSome = true) k ↔
        (k,Event.payCreditor) ∈ file.events) ∧
      w.paid 0 j = (if seen file.events file.asOf .payCreditor then file.principal else 0) := by
  obtain ⟨u,_,_,pos,le,paid,q,e,_,v⟩ := h
  have a : (BookCreditorCuts.start n (sumMembers 1 r)).remaining = sumMembers 1 r := by
    simp [BookCreditorCuts.start,PluralObligation.Account.start,PluralObligation.Account.remaining,
      PluralObligation.Account.received]
  have cap : q.principal ≤ (BookCreditorCuts.start n (sumMembers 1 r)).remaining := by
    rw [a,v.1]; exact le
  refine ⟨q,e,cap,fun now => ?_,findReturn file q e pos,fun k => findCollection file q e k _ cap j,?_⟩
  · rw [receipt file q e now _ cap j,a,(u.2.1 w mem).2]
  simp [paid w mem,received]

theorem return105 (h : Sheet) (k : Nat) (moved : (k,Event.refundDebtor) ∈ file.events) :
    ∃ q, calculate file = some q ∧ ∀ now, q.credited now =
      if day ≤ now ∧ now < k then file.principal else 0 := by
  obtain ⟨_,_,e,_,_,_,q,u,_⟩ := h
  exact ⟨q,u,fun now => by rw [restored file q u k moved now,e]⟩

theorem distribute105 (h : Sheet)
    (collected : seen file.events file.asOf .payCreditor = true)
    (d : Division n file.principal) (ps : List (Fin n × Nat)) :
    (∀ now, seen file.events now .refundDebtor ≠ true) ∧
    (∀ w ∈ x :: xs, w.paid 0 j = file.principal) ∧
    (internal j d ps).book.remaining = sumMembers n
      (fun k => (if k = j then 0 else d.amount k) - BookPriorityClaim.paidTo ps k) := by
  obtain ⟨_,_,_,_,_,paid,q,e,_⟩ := h
  have s := (distribution j d file.principal (Nat.le_refl _)).2 ps
  exact ⟨fun now => exclusive file q e _ now collected,
    fun w m => by simp [paid w m,received,collected],
    s.1.symm.trans (congrArg (sumMembers n) (funext s.2))⟩

end Obligations.Audit.BookDepositCuts
