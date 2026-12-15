import Audit.BookFillOffsetFit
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
variable (x : Option Nat) (comparison : Nat)
variable (s : Supply Id Party (fields Id Party (resultKind V)) afterOffset)
local notation "D" => rest terms (plus p b other c (withCharges p q (withOffset q x comparison s)))
local notation "R" => refsAt (location p cut day D)
local notation "W" => whole p out a b other cut day amount D


theorem thirteen_all (ok : BookSanctions.valid q) (ord : b ≤ a) (lastOK : matchesLast p out b) :
    (∀ u, histories cut day u → ∀ js ks,
      completeTest (location p cut day D) (BookColumns.plan R W) q.reading u js ks) ↔
    aligned p q b ∧ ∀ files : Lawsuits Id Party,
      allReady terms files q.reading s ∧
      ∃ n, (lo amount (summaryOf out cut day files) ≤ n ∧ n ≤ hi amount (summaryOf out cut day files)) ∧
      ∃ (z : BookSanctions.Result) (v : Damages.DefaultInterest.Claims Id Party) (tail : (k : X) → V k),
        accepted q x z ∧ Witness (DefaultInterestConsistency.model Id Party) q.interest v ∧
        allFit terms files q.reading s (fullRecord p b other c a n (extras q x v (output z tail))) := by
  rw [twelve_all _ _ _ _ _ _ _ _ _ _ _ _ ok ord lastOK]
  apply and_congr_right
  intro _
  apply forall_congr'
  intro files
  unfold withOffset
  rw [add_ready offsetRoot _ s terms files q.reading wantOffset (leader_root offsetRoot),
    and_iff_right (offset_ready q terms files x comparison ok)]
  apply and_congr_right
  intro _
  constructor
  · rintro ⟨n,bounds,y,v,t,w,h,fit⟩
    rw [add_fits offsetRoot _ s terms files q.reading wantOffset (leader_root offsetRoot)] at fit
    obtain ⟨eq,z⟩ := (exact_offset q terms files x comparison (fullRecord p b other c a n (extras q y v t)) ok).mp ⟨w,fit.1⟩
    change y = x at eq
    subst y
    refine ⟨n,bounds,t none,v,fun k => t (some k),z,h,?_⟩
    have e : output (t none) (V := V) (fun k => t (some k)) = t := by
      funext k
      cases k <;> rfl
    rw [e]
    exact fit.2
  rintro ⟨n,bounds,z,v,t,w,h,fit⟩
  let o := fullRecord p b other c a n (extras q x v (output z t))
  obtain ⟨allow,line⟩ := (exact_offset q terms files x comparison o ok).mpr ⟨rfl,w⟩
  exact ⟨n,bounds,x,v,output z t,allow,h,
    (add_fits offsetRoot _ s terms files q.reading wantOffset (leader_root offsetRoot) o).mpr ⟨line,fit⟩⟩

end Obligations.Audit.BookFill
