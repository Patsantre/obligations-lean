import Audit.BookFillJournal
namespace Obligations.Audit.BookFill
open Consistency Composition Paragraphs ParagraphSources RegistryIdentity BookReadings BookChronology
open BookSuretyPayment
open Surety (Moment ConsecutivePayments PostedPayments)
variable {Id Party X : Type} {V : X → Type}
variable [DecidableEq Id] [DecidableEq Party]
  (p : ConsecutivePayments Id Party) (q : BookSanctions.Case Id Party)
  (terms : Terms) (xs : Lawsuits Id Party)
variable (b other : Nat) (c : BookPayments.Contract) (a : Nat)
  (out : PostedPayments Id Party) (cut : Moment) (day amount : Nat)
variable (s : Supply Id Party (fields Id Party V) afterCharges)
local notation "D" => rest terms (plus p b other c (withCharges p q s))
local notation "R" => refsAt (location p cut day D)
local notation "W" => whole p out a b other cut day amount D

theorem twelve_output (ok : BookSanctions.valid q) (ord : b ≤ a) (lastOK : matchesLast p out b)
    (o : Full (fields Id Party V)) :
    (∃ rows, Witness (registry R (BookColumns.plan R W) (fun _ => True))
      (assess (stamp cut day xs) q.reading) (o,rows)) ↔
      twelve p q terms xs b other c a out cut day amount o ∧ allFit terms xs q.reading s o := by
  rw [seven_output _ _ _ _ _ _ _ _ _ _ _ _ _ _ ord, and_iff_right lastOK, with_fit _ _ _ _ _ _ ok,
    twelve_exact _ _ _ _ _ _ _ _ _ _ _ _ ok ord lastOK _]
  constructor
  · rintro ⟨⟨n,bounds,e⟩,w,base,v,h⟩
    obtain ⟨t,rfl⟩ := (record_exact p b other c o a n).mp ⟨e,w⟩
    exact ⟨⟨(same_iff ..).mp base,v,n,bounds,t,rfl⟩,h⟩
  rintro ⟨⟨base,v,n,bounds,t,rfl⟩,h⟩
  exact ⟨⟨n,bounds,rfl⟩,(right p b c _).mpr rfl,(same_iff ..).mpr base,v,h⟩

theorem twelve_all (ok : BookSanctions.valid q) (ord : b ≤ a) (lastOK : matchesLast p out b) :
    (∀ u, histories cut day u → ∀ js ks,
      completeTest (location p cut day D) (BookColumns.plan R W) q.reading u js ks) ↔
    aligned p q b ∧ ∀ files : Lawsuits Id Party,
      allReady terms files q.reading s ∧
      ∃ n, (lo amount (summaryOf out cut day files) ≤ n ∧ n ≤ hi amount (summaryOf out cut day files)) ∧
      ∃ (x : Option Nat) (v : Damages.DefaultInterest.Claims Id Party) (tail : (k : X) → V k),
        BookSanctions.allowed q x ∧ Witness (DefaultInterestConsistency.model Id Party) q.interest v ∧
        allFit terms files q.reading s (fullRecord p b other c a n (extras q x v tail)) := by
  rw [full_check _ _ _ _ _ _ _ _ _ _ _ _ ord lastOK]
  constructor
  · intro test
    have link : aligned p q b := by
      obtain ⟨_,m,_,t,h⟩ := test []
      exact (same_iff p q b other c a m t).mp ((with_fit _ _ _ _ _ _ ok).mp h).1
    refine ⟨link,fun files => ?_⟩
    obtain ⟨g,n,bounds,t,h⟩ := test files
    obtain ⟨_,⟨e,w,v⟩,fit⟩ := (with_fit _ _ _ _ _ _ ok).mp h
    let tail : (k : X) → V k := fun k => t (.inr (some k))
    have same : t = extras q (t (.inl true)) (t (.inr none)) tail := by
      funext k
      rcases k with (_|_)|(_|_)
      · exact e
      all_goals rfl
    refine ⟨(with_ready _ _ _ _ _ ok).mp g,n,bounds,t (.inl true),t (.inr none),tail,w,v,?_⟩
    rw [← same]
    exact fit
  rintro ⟨link,test⟩ files
  obtain ⟨g,n,bounds,x,v,tail,w,h,fit⟩ := test files
  exact ⟨(with_ready _ _ _ _ _ ok).mpr g,n,bounds,extras q x v tail,
    (with_fit _ _ _ _ _ _ ok).mpr ⟨(same_iff ..).mpr link,⟨rfl,w,h⟩,fit⟩⟩

end Obligations.Audit.BookFill
