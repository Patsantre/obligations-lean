import Audit.BookTraceLoanAtlasRegister
namespace Obligations.Audit.BookFill.Intake
open Consistency Composition Paragraphs ParagraphSources RegistryIdentity BookReadings BookChronology
open BookSuretyPayment
open Surety (Moment ConsecutivePayments PostedPayments)
variable {Id Party : Type} [DecidableEq Id] [DecidableEq Party]

namespace OriginTrace
open Origin Versions
variable {Bank : Type} [DecidableEq Bank] (z : Packet Party Bank)
set_option maxHeartbeats 800000
set_option maxRecDepth 8192


namespace Capital
open Surety.Deadline Surety.Lifecycle

namespace Atlas
open Versions.Catalog Identity

variable {J : Type _} (u : J → Request) (p : J → Protected)

def allowed (q : Request) (n : Nat) :=
  minimum q ≤ n ∧ n ≤ maximum q ∧ ∀ j, u j = q →
    (p j).confirmed ≤ n ∧ n ≤ (p j).confirmed + (p j).undecided

def observations (g : Question → Reply) :=
  ∀ j, ∃ n, g (issue (u j)) = decisionOf n ∧
    (p j).confirmed ≤ n ∧ n ≤ (p j).confirmed + (p j).undecided

theorem limits {g : Question → Reply} (ok : sound g) (data : observations u p g)
    {q : Request} (valid : SuretyConsistency.filingModel.admissible q)
    {n : Nat} (e : g (issue q) = decisionOf n) : allowed u p q n := by
  obtain ⟨a,b⟩ := required valid ok e
  refine ⟨a,b,?_⟩
  intro j eq
  obtain ⟨v,r,l⟩ := data j
  rw [eq,e] at r
  rwa [decision_inj r]

theorem consistent {g : Question → Reply} (ok : sound g) (data : observations u p g)
    (valid : ∀ j, SuretyConsistency.filingModel.admissible (u j)) :
    compatibleClaims (fun _ => ()) u p := by
  intro i j _ same
  obtain ⟨n,e,_⟩ := data i
  obtain ⟨a,b,all⟩ := limits u p ok data (valid i) e
  rw [← same]
  exact Nat.le_trans (Nat.max_le.mpr ⟨a,(all i rfl).1⟩) (Nat.le_min.mpr ⟨b,(all j same.symm).2⟩)

theorem inhabited (h : compatibleClaims (fun _ => ()) u p)
    (q : Request) (valid : SuretyConsistency.filingModel.admissible q) :
    ∃ n, allowed u p q n := by
  obtain ⟨pick,hit⟩ := choose_claims _ _ _ h
  have fit : minimum q ≤ award (pick ()) q ∧ award (pick ()) q ≤ maximum q :=
    (award_ok _ _ valid).1
  refine ⟨_,fit.1,fit.2,?_⟩
  intro j eq
  rw [← eq]
  exact hit j

theorem convex {q : Request} {l n h : Nat} (a : allowed u p q l) (b : allowed u p q h)
    (left : l ≤ n) (right : n ≤ h) : allowed u p q n :=
  ⟨Nat.le_trans a.1 left,Nat.le_trans right b.2.1,fun j e =>
    ⟨Nat.le_trans (a.2.2 j e).1 left,Nat.le_trans right (b.2.2 j e).2⟩⟩

private theorem leastOf (F : Nat → Prop) (n : Nat) (ok : F n) :
    ∃ a, F a ∧ ∀ x, F x → a ≤ x := by
  induction n using Nat.strongInductionOn with
  | ind n ih =>
    by_cases h : ∃ m, m < n ∧ F m
    · obtain ⟨m,e,f⟩ := h
      exact ih m e f
    exact ⟨n,ok,fun x hx => Nat.le_of_not_lt (fun lt => h ⟨x,lt,hx⟩)⟩

theorem interval (h : compatibleClaims (fun _ => ()) u p)
    (q : Request) (valid : SuretyConsistency.filingModel.admissible q) :
    ∃ a b, a ≤ b ∧ ∀ n, allowed u p q n ↔ a ≤ n ∧ n ≤ b := by
  obtain ⟨x,w⟩ := inhabited _ _ h q valid
  obtain ⟨a,left,least⟩ := leastOf _ _ w
  let F (d : Nat) := ∃ n, allowed u p q n ∧ maximum q - n = d
  obtain ⟨_,⟨b,right,rfl⟩,small⟩ := leastOf F (maximum q - x) ⟨_,w,rfl⟩
  refine ⟨a,b,least b right,fun n => ⟨fun hn => ⟨least n hn,?_⟩,
    fun z => convex u p left right z.1 z.2⟩⟩
  have le := small _ ⟨n,hn,rfl⟩
  have bound := hn.2.1
  omega
end Atlas
end Capital
end OriginTrace
end Obligations.Audit.BookFill.Intake
