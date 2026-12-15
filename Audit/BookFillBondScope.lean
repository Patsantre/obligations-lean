import Audit.BookFillBondFit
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
variable (s : Supply Id Party (saleFields Id Party V) afterSale)
local notation "D" => rest terms (plus p b other c (withCharges p q (withOffset q x comparison (withActor q u f closed (withBond p hearing out pool cash s)))))
local notation "R" => refsAt (location p cut day D)
local notation "W" => whole p out a b other cut day amount D


def saleTail (y : Option Surety.Distribution) (tail : (k : X) → V k) : (j : Option X) → saleKind V j
  | none => y
  | some k => tail k

theorem twentyOne_all (ok : BookSanctions.valid q) (ord : b ≤ a) (lastOK : matchesLast p out b)
    (act : actorOK q u) (fault : faultOK q f closed) :
    (∀ t, histories cut day t → ∀ js ks,
      completeTest (location p cut day D) (BookColumns.plan R W) q.reading t js ks) ↔
    aligned p q b ∧ connected q u f closed ∧ heard p hearing = .ok b ∧
    bookBalance p out = .ok pool ∧ ∀ files : Lawsuits Id Party,
      allReady terms files q.reading s ∧
      ∃ n, (lo amount (summaryOf out cut day files) ≤ n ∧ n ≤ hi amount (summaryOf out cut day files)) ∧
      ∃ (z : BookSanctions.Result) (v : Damages.DefaultInterest.Claims Id Party) (tail : (k : X) → V k),
        accepted q x z ∧ Witness (DefaultInterestConsistency.model Id Party) q.interest v ∧
        allFit terms files q.reading s (fullRecord p b other c a n (extras q x v
          (output z (episodeTail q (saleTail (payout terms pool cash q.reading) tail))))) := by
  rw [sixteen_all _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ ok ord lastOK act fault]
  apply and_congr_right
  intro _
  apply and_congr_right
  intro _
  constructor
  · intro test
    obtain ⟨_,_,_,_,_,_,_,_,fitsAll⟩ := test []
    obtain ⟨heardOK,⟨poolOK,_⟩,_⟩ := (bond_all_fit _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ lastOK).mp fitsAll
    refine ⟨heardOK,poolOK,fun files => ?_⟩
    obtain ⟨g,n,bounds,z,v,t,w,h,fit⟩ := test files
    obtain ⟨_,⟨_,e⟩,restOK⟩ := (bond_all_fit _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ lastOK).mp fit
    refine ⟨(bond_all_ready ..).mp g,n,bounds,z,v,fun k => t (some k),w,h,?_⟩
    have eq : saleTail (V := V) (payout terms pool cash q.reading) (fun k => t (some k)) = t := by
      funext k
      cases k
      · exact e.symm
      rfl
    rw [eq]
    exact restOK
  rintro ⟨heardOK,poolOK,test⟩ files
  obtain ⟨g,n,bounds,z,v,t,w,h,fit⟩ := test files
  exact ⟨(bond_all_ready ..).mpr g,n,bounds,z,v,saleTail (payout terms pool cash q.reading) t,w,h,
    (bond_all_fit _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ lastOK).mpr ⟨heardOK,⟨poolOK,rfl⟩,fit⟩⟩

def afterSales (n : Paragraph) :=
  match n with
  | ⟨.security,⟨5,_⟩⟩ | ⟨.security,⟨9,_⟩⟩ => false
  | _ => afterActors n

theorem sales_exact (n : Paragraph) : afterSales n = true ↔ afterSale n := by
  unfold afterSales afterSale afterBond exceptFor
  split
  · exact iff_of_false (by decide) (fun h => h.1.2 rfl)
  · exact iff_of_false (by decide) (fun h => h.2 rfl)
  rename_i h g
  rw [actors_exact]
  exact ⟨fun e => ⟨⟨e,fun eq => by subst n; exact h (by decide) rfl⟩,
    fun eq => by subst n; exact g (by decide) rfl⟩,fun e => e.1.1⟩

theorem count_sales :
    (ParagraphReview.paragraphs.filter fun n => afterSales (leader n)).length = 84 ∧
    (roots.filter afterSales).length = 68 := ⟨rfl,rfl⟩

end Obligations.Audit.BookFill
