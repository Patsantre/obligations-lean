import Audit.BookFillActorFit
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
variable (s : Supply Id Party (accountFields Id Party V) afterActor)
local notation "D" => rest terms (plus p b other c (withCharges p q (withOffset q x comparison (withActor q u f closed s))))
local notation "R" => refsAt (location p cut day D)
local notation "W" => whole p out a b other cut day amount D


def episodeTail (tail : (k : X) → V k) : (j : Option X) → actorKind Id Party V j
  | none => episodeKey q
  | some k => tail k

theorem sixteen_all (ok : BookSanctions.valid q) (ord : b ≤ a) (lastOK : matchesLast p out b)
    (act : actorOK q u) (fault : faultOK q f closed) :
    (∀ t, histories cut day t → ∀ js ks,
      completeTest (location p cut day D) (BookColumns.plan R W) q.reading t js ks) ↔
    aligned p q b ∧ connected q u f closed ∧ ∀ files : Lawsuits Id Party,
      allReady terms files q.reading s ∧
      ∃ n, (lo amount (summaryOf out cut day files) ≤ n ∧ n ≤ hi amount (summaryOf out cut day files)) ∧
      ∃ (z : BookSanctions.Result) (v : Damages.DefaultInterest.Claims Id Party) (tail : (k : X) → V k),
        accepted q x z ∧ Witness (DefaultInterestConsistency.model Id Party) q.interest v ∧
        allFit terms files q.reading s (fullRecord p b other c a n (extras q x v (output z (episodeTail q tail)))) := by
  rw [thirteen_all _ _ _ _ _ _ _ _ _ _ _ _ _ _ ok ord lastOK]
  apply and_congr_right
  intro _
  constructor
  · intro test
    have link : connected q u f closed := by
      obtain ⟨_,_,_,_,_,_,_,_,fitsAll⟩ := test []
      exact ((actor_all_fit _ _ _ _ _ _ _ _ fault).mp fitsAll).1.1
    refine ⟨link,fun files => ?_⟩
    obtain ⟨g,n,bounds,z,v,t,w,h,fit⟩ := test files
    obtain ⟨⟨_,e⟩,restOK⟩ := (actor_all_fit _ _ _ _ _ _ _ _ fault).mp fit
    refine ⟨(actor_ready _ _ _ _ _ _ _ act fault).mp g,n,bounds,z,v,fun k => t (some k),w,h,?_⟩
    have eq : episodeTail q (V := V) (fun k => t (some k)) = t := by
      funext k
      cases k
      · exact e.symm
      rfl
    rw [eq]
    exact restOK
  rintro ⟨link,test⟩ files
  obtain ⟨g,n,bounds,z,v,t,w,h,fit⟩ := test files
  exact ⟨(actor_ready _ _ _ _ _ _ _ act fault).mpr g,n,bounds,z,v,episodeTail q t,w,h,
    (actor_all_fit _ _ _ _ _ _ _ _ fault).mpr ⟨⟨link,rfl⟩,fit⟩⟩

def afterActors (n : Paragraph) :=
  match n with
  | ⟨.liability,⟨9,_⟩⟩ | ⟨.liability,⟨10,_⟩⟩ => false
  | _ => stillNeeded n

theorem actors_exact (n : Paragraph) : afterActors n = true ↔ afterActor n := by
  unfold afterActors afterActor afterFault exceptFor
  split
  · exact iff_of_false (by decide) (fun h => h.1.2 rfl)
  · exact iff_of_false (by decide) (fun h => h.2 rfl)
  rename_i h g
  rw [needed_exact]
  exact ⟨fun e => ⟨⟨e,fun eq => by subst n; exact h (by decide) rfl⟩,
    fun eq => by subst n; exact g (by decide) rfl⟩,fun e => e.1.1⟩

theorem count_actors :
    (ParagraphReview.paragraphs.filter fun n => afterActors (leader n)).length = 89 ∧
    (roots.filter afterActors).length = 70 := ⟨rfl,rfl⟩

end Obligations.Audit.BookFill
