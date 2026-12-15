import Audit.BookFillGroupWindow
import Audit.BookFillTitleTests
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

variable (tail : (k : X) → V k)
local notation "F" => titleTail p d m onDay cut g acct tail
local notation "E" => extendIV p b cut d m F

def thirtyTwoRows : List (Paragraph × Unit) :=
  titleKeys.map (fun k => (titleRoot k,())) ++ twentySevenRows

theorem thirtyTwo_program (ok : BookSanctions.valid q)
    (run : p.post = .ok out) (before : due p p.opening = .ok a) (after : due p (first p) = .ok b)
    (ord : b ≤ a) (cap : b ≤ principal p) (link : sameClaim p q out)
    (fault : faultOK q f closed) (same : connected q u f closed)
    (bondOK : heard p hearing = .ok b) (sale : Realized p q terms out cut day amount pool cash onDay d)
    (act : actorOK q u) (initial : balancedBefore p) (deal : ResaleOK p d m onDay cut)
    (valid : TitleOK p d m cut g acct)
    (matchDoc : sameDocument p d m cut g) (allowed : BookSanctions.allowed q x)
    (keys : List (BookSuretyPayment.Key ⊕ Option (Bool ⊕ Option (Option (Option (Option (SuccessorKey ⊕ (TitleKey ⊕ X)))))))) :
    ∀ files : Lawsuits Id Party,
      passesTest R (BookColumns.plan R W) q.reading ⟨stamp cut day files,thirtyTwoRows,keys⟩ := by
  intro files
  let t := summaryOf B cut day files
  have bounds := (range cut day amount t _).mp (endpoints cut day amount t (summary_ok B cut day files).2).1
  obtain ⟨z,v,⟨⟨⟨h,line⟩,attr⟩,bond,paid⟩,iv,_⟩ := (jointIV_exact p q terms files b other c a
    out cut day amount x comparison u f closed hearing pool cash onDay d m F ok run before after
    ord cap link fault same bondOK sale initial deal allowed (lo amount t) (ledgerIV p b d m cut)).mpr ⟨bounds,rfl⟩
  let o := fullRecord p b other c a (lo amount t)
    (extras q x v (output z (episodeTail q (saleTail (some d) E))))
  have prior := twentySeven_rows p q terms files b other c a out cut day amount x comparison u f closed
    hearing pool cash onDay d m S ok ord (last p out a b run before after) act fault deal o h line attr bond paid iv
  have fitsNew := (title_group_fit p terms files d m onDay cut q.reading g acct o deal valid rfl).mpr
    ⟨matchDoc,rfl⟩
  have rows (j : Paragraph × Unit) (mem : j ∈ thirtyTwoRows) :
      LocalVariants.validUse (row R (BookColumns.book R W) j) (assess (stamp cut day files) q.reading) ∧
      BookColumns.accepts R W (stamp cut day files) q.reading o j := by
    rcases (ChoiceLossBook.mem_append ..).mp mem with new|old
    · obtain ⟨k,_,rfl⟩ := List.mem_map.mp new
      have miss : missing (titleRoot k) := by cases k <;> rfl
      have lead : leader (titleRoot k) = titleRoot k := by cases k <;> rfl
      have need : afterIV (leader (titleRoot k)) := lead.symm ▸ needTitle k
      have key (l : Paragraph) (hl : afterIV l) (e : l = titleRoot k) :
          ready (S l hl) terms files q.reading ∧ fits (S l hl) terms files q.reading o := by
        subst l
        unfold withTitle
        rw [inserted titleRoot _ s distinctTitle]
        exact ⟨title_ready p terms files d m onDay cut q.reading g acct valid k,fitsNew k⟩
      exact later_row p q terms files b other c a out cut day amount x comparison u f closed
        hearing pool cash onDay d m S o (titleRoot k) miss need (key _ need lead).1 (key _ need lead).2
    exact prior j old
  exact BookColumns.subset R W _ _ _ _ (fun i mem => (rows i mem).1) (fun i mem => (rows i mem).2) keys

end Obligations.Audit.BookFill
