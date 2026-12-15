import Audit.BookFillSuccessorAdd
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
variable (u : PerformerConsistency.History Id Party) (f : Moment → Responsibility.Facts Id)
  (closed : Option Moment)
variable (hearing : Surety.Hearing Id Party) (pool : Surety.Balances) (cash : Nat)
variable (onDay : Nat) (d : Surety.Distribution)
local notation "B" => receive out onDay d
variable (m : Resale Id Party)
variable (s : Supply Id Party (ivFields Id Party V) afterIV)
local notation "D" => rest terms (plus p b other c (withCharges p q (withOffset q x comparison (withActor q u f closed (withBond p hearing B pool cash (withIV p b cut d m s))))))
local notation "R" => refsAt (location p cut day D)
local notation "W" => whole p B a b other cut day amount D


theorem twentySeven_all (ok : BookSanctions.valid q)
    (run : p.post = .ok out) (before : due p p.opening = .ok a) (after : due p (first p) = .ok b)
    (ord : b ≤ a) (cap : b ≤ principal p) (link : sameClaim p q out)
    (fault : faultOK q f closed) (same : connected q u f closed)
    (bondOK : heard p hearing = .ok b) (sale : Realized p q terms out cut day amount pool cash onDay d)
    (act : actorOK q u) (initial : balancedBefore p) (deal : ResaleOK p d m onDay cut) :
    (∀ t, histories cut day t → ∀ js ks,
      completeTest (location p cut day D) (BookColumns.plan R W) q.reading t js ks) ↔
    ∀ files : Lawsuits Id Party,
      allReady terms files q.reading s ∧
      ∃ n, (lo amount (summaryOf B cut day files) ≤ n ∧ n ≤ hi amount (summaryOf B cut day files)) ∧
      ∃ (z : BookSanctions.Result) (v : Damages.DefaultInterest.Claims Id Party) (tail : (k : X) → V k),
        accepted q x z ∧ Witness (DefaultInterestConsistency.model Id Party) q.interest v ∧
        allFit terms files q.reading s (fullRecord p b other c a n (extras q x v
          (output z (episodeTail q (saleTail (some d) (extendIV p b cut d m tail)))))) := by
  rw [receipt_all p q terms b other c a out cut day amount x comparison u f closed hearing
    pool cash onDay d (withIV p b cut d m s) ok run before after ord cap link act fault same bondOK sale]
  apply forall_congr'
  intro files
  constructor
  · rintro ⟨g,n,bounds,z,v,t,w,h,fit⟩
    obtain ⟨localOK,restOK⟩ := (iv_all_fit ..).mp fit
    have e := ((iv_fit _ _ _ _ _ _ _ _ _ _ deal cap).mp localOK).2.2.2
    refine ⟨(iv_all_ready _ _ _ _ _ _ _ _ _ _ deal).mp g,n,bounds,z,v,fun k => t (.inr k),w,h,?_⟩
    have eq : extendIV p b cut d m (V := V) (fun k => t (.inr k)) = t := by
      funext k
      cases k with
      | inl i => exact congrFun e.symm i
      | inr i => rfl
    rw [eq]
    exact restOK
  rintro ⟨g,n,bounds,z,v,t,w,h,fit⟩
  refine ⟨(iv_all_ready _ _ _ _ _ _ _ _ _ _ deal).mpr g,n,bounds,z,v,extendIV p b cut d m t,w,h,
    (iv_all_fit ..).mpr ⟨?_,fit⟩⟩
  exact (iv_fit _ _ _ _ _ _ _ _ _ _ deal cap).mpr
    ⟨credit_exact p q terms b a out cut day amount pool cash onDay d run before after initial sale,rfl,rfl,rfl⟩

def afterTransfers (n : Paragraph) :=
  match n with
  | ⟨.succession,⟨5,_⟩⟩ | ⟨.succession,⟨0,_⟩⟩ | ⟨.succession,⟨3,_⟩⟩ | ⟨.succession,⟨4,_⟩⟩ => false
  | _ => afterSales n

theorem transfers_exact (n : Paragraph) : afterTransfers n = true ↔ afterIV n := by
  unfold afterTransfers afterIV afterLetter afterResale afterFinance exceptFor
  split
  · exact iff_of_false (by decide) (fun h => h.1.1.1.2 rfl)
  · exact iff_of_false (by decide) (fun h => h.1.1.2 rfl)
  · exact iff_of_false (by decide) (fun h => h.1.2 rfl)
  · exact iff_of_false (by decide) (fun h => h.2 rfl)
  rename_i h g j k
  rw [sales_exact]
  exact ⟨fun e => ⟨⟨⟨⟨e,fun eq => by subst n; exact h (by decide) rfl⟩,
    fun eq => by subst n; exact g (by decide) rfl⟩,fun eq => by subst n; exact j (by decide) rfl⟩,
    fun eq => by subst n; exact k (by decide) rfl⟩,fun e => e.1.1.1.1⟩

theorem count_transfers :
    (ParagraphReview.paragraphs.filter fun n => afterTransfers (leader n)).length = 78 ∧
    (roots.filter afterTransfers).length = 64 := ⟨rfl,rfl⟩

end Obligations.Audit.BookFill
