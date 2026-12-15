import Audit.BookTraceConstraint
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


open Versions.Catalog
variable {I : Type} (fs : I → Desk.Form Party Bank) (held : I → Bool)
  (law : Law) (C : (I → Cash → Nat) → Prop)

def totals (i : I) := (extractCash (fs i)).getD (fun _ => 0)

def linked :=
  ∃ (ts : ∀ i, File (fs i) sarbash) (rule : PolicyByFacts)
    (next : I ⊕ OpenFile Party sarbash → Origin.Source Party sarbash),
    let a := addOpen (sources ts)
    let l := retainLocks (P := Party) (r := sarbash) (fun i => held i = true)
    let f := applyContext law rule
    sound f ∧ (∀ i, exactSource ts i (next i) ∧ retains a l i (next i) ∧ reflects (next i) (byFacts rule)) ∧
    (∀ (J : Type) (use : J → I ⊕ OpenFile Party sarbash),
      settlement (a ∘ use) (l ∘ use) (next ∘ use) ∧ certifiedBy (next ∘ use) f) ∧
    satisfiesCash (next ∘ Sum.inl) f C

theorem totals_exact {i : I} (t : File (fs i) sarbash) {s : Origin.Source Party sarbash}
    (h : Preserved t.start s) : amounts s.book = totals fs i := by
  unfold totals
  rw [extract_exact t,preserved_value h]
  rfl

theorem linked_exact :
    linked fs held law C ↔ (∃ rule, governed fs held law rule) ∧ C (totals fs) := by
  constructor
  · rintro ⟨ts,rule,next,good,ok,all,money⟩
    refine ⟨⟨rule,ts,next,good,ok,all⟩,?_⟩
    have eq : (fun i => amounts ((next ∘ Sum.inl) i).book) = totals fs :=
      funext fun i => totals_exact fs (ts i) (ok (.inl i)).2.1.1
    rw [← eq]
    exact ((cash_exact ..).mp money).2
  rintro ⟨⟨rule,ts,next,good,ok,all⟩,money⟩
  refine ⟨ts,rule,next,good,ok,all,(cash_exact ..).mpr ⟨(all I Sum.inl).2,?_⟩⟩
  have eq : (fun i => amounts ((next ∘ Sum.inl) i).book) = totals fs :=
    funext fun i => totals_exact fs (ts i) (ok (.inl i)).2.1.1
  exact eq.symm ▸ money

def testCash (ids : List I) (test : (I → Cash → Nat) → Bool) :=
  Desk.compact fs held sarbash ids && test (totals fs)

theorem testCash_exact (ids : List I) (cover : ∀ i, i ∈ ids) (test : (I → Cash → Nat) → Bool)
    (h : coversSources Party sarbash law) :
    testCash fs held ids test = true ↔ linked fs held law (fun x => test x = true) := by
  rw [testCash,Bool.and_eq_true,screen_exact _ _ _ cover h,linked_exact]

end OriginTrace
end Obligations.Audit.BookFill.Intake
