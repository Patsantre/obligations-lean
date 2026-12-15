import Audit.BookFillTitleGroup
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
variable (g : DealFacts Id Party) (acct : Collection Id Party d)
variable (s : Supply Id Party (titleFields Id Party V) afterTitle)
local notation "S" => withTitle p d m onDay cut g acct s
local notation "D" => rest terms (plus p b other c (withCharges p q (withOffset q x comparison (withActor q u f closed (withBond p hearing B pool cash (withIV p b cut d m S))))))
local notation "R" => refsAt (location p cut day D)
local notation "W" => whole p B a b other cut day amount D


theorem thirtyTwo_all (ok : BookSanctions.valid q)
    (run : p.post = .ok out) (before : due p p.opening = .ok a) (after : due p (first p) = .ok b)
    (ord : b ≤ a) (cap : b ≤ principal p) (link : sameClaim p q out)
    (fault : faultOK q f closed) (same : connected q u f closed)
    (bondOK : heard p hearing = .ok b) (sale : Realized p q terms out cut day amount pool cash onDay d)
    (act : actorOK q u) (initial : balancedBefore p) (deal : ResaleOK p d m onDay cut)
    (valid : TitleOK p d m cut g acct) :
    (∀ t, histories cut day t → ∀ js ks,
      completeTest (location p cut day D) (BookColumns.plan R W) q.reading t js ks) ↔
    sameDocument p d m cut g ∧ ∀ files : Lawsuits Id Party,
      allReady terms files q.reading s ∧
      ∃ n, (lo amount (summaryOf B cut day files) ≤ n ∧ n ≤ hi amount (summaryOf B cut day files)) ∧
      ∃ (z : BookSanctions.Result) (v : Damages.DefaultInterest.Claims Id Party) (tail : (k : X) → V k),
        accepted q x z ∧ Witness (DefaultInterestConsistency.model Id Party) q.interest v ∧
        allFit terms files q.reading s (fullRecord p b other c a n (extras q x v
          (output z (episodeTail q (saleTail (some d)
            (extendIV p b cut d m (titleTail p d m onDay cut g acct tail))))))) := by
  rw [twentySeven_all p q terms b other c a out cut day amount x comparison u f closed hearing
    pool cash onDay d m S ok run before after ord cap link fault same bondOK sale act initial deal]
  have spread (files : Lawsuits Id Party) n z v (t : (k : TitleKey ⊕ X) → titleType Id Party V k) :=
    title_all_fit p terms files d m onDay cut q.reading g acct
      (fullRecord p b other c a n (extras q x v (output z (episodeTail q (saleTail (some d)
        (extendIV p b cut d m t)))))) s deal valid rfl
  constructor
  · intro test
    obtain ⟨_,n,_,z,v,t,_,_,fitsAll⟩ := test []
    refine ⟨((spread [] n z v t).mp fitsAll).1.1,fun files => ?_⟩
    obtain ⟨readyAll,l,bounds,y,w,tail,admitY,h,fit⟩ := test files
    obtain ⟨⟨_,e⟩,restOK⟩ := (spread files l y w tail).mp fit
    refine ⟨(title_all_ready _ _ _ _ _ _ _ _ _ _ _ valid).mp readyAll,l,bounds,y,w,
      fun k => tail (.inr k),admitY,h,?_⟩
    have eq : titleTail p d m onDay cut g acct (V := V) (fun k => tail (.inr k)) = tail := by
      funext k
      cases k with
      | inl i => exact congrFun e.symm i
      | inr i => rfl
    rw [eq]
    exact restOK
  rintro ⟨matchDoc,test⟩ files
  obtain ⟨readyAll,n,bounds,z,v,t,w,h,fit⟩ := test files
  exact ⟨(title_all_ready _ _ _ _ _ _ _ _ _ _ _ valid).mpr readyAll,n,bounds,z,v,
    titleTail p d m onDay cut g acct t,w,h,(spread files n z v _).mpr ⟨⟨matchDoc,rfl⟩,fit⟩⟩

def titleKeys : List TitleKey := [.ban,.time,.form,.money,.risk]
theorem allKeys (k : TitleKey) : k ∈ titleKeys := by cases k <;> decide

local instance : DecidableEq Chapter := by
  intro a b; cases a <;> cases b <;> first | exact isTrue rfl | exact isFalse (by intro h; cases h)

local instance : DecidableEq Paragraph := by
  rintro ⟨c,i⟩ ⟨d,j⟩
  by_cases same : c = d
  · subst d
    by_cases num : i = j
    · subst j; exact isTrue rfl
    exact isFalse (by intro eq; cases eq; exact num rfl)
  exact isFalse (by intro eq; cases eq; exact same rfl)

def afterTitles (n : Paragraph) :=
  afterTransfers n && !(titleKeys.any fun k => decide (titleRoot k = n))

theorem titles_exact (n : Paragraph) : afterTitles n = true ↔ afterTitle n := by
  simp only [afterTitles,Bool.and_eq_true,transfers_exact,afterTitle,outside,Bool.not_eq_true,List.any_eq_true,decide_eq_true_eq]
  simp only [Bool.not_eq_true']
  rw [← Bool.not_eq_true,List.any_eq_true]
  simp [allKeys]

theorem count_titles :
    (ParagraphReview.paragraphs.filter fun n => afterTitles (leader n)).length = 73 ∧
    (roots.filter afterTitles).length = 59 := ⟨rfl,rfl⟩

end Obligations.Audit.BookFill
