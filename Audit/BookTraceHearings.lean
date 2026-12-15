import Audit.BookTraceDocket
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
variable {I : Type} {J : Type _} (fs : I → Desk.Form Party Bank) (held : I → Bool)
  (atFile : J → I) (xs : J → Lawsuits String Party) (target : J → Nat)
  (C : (I → Cash → Nat) → Prop)

def withHearings :=
  ∃ (ts : ∀ i, File (fs i) sarbash)
    (next : I ⊕ OpenFile Party sarbash → Origin.Source Party sarbash)
    (f : Identity.Question → Identity.Reply),
    let a := addOpen (sources ts)
    let l := retainLocks (P := Party) (r := sarbash) (fun i => held i = true)
    sound f ∧ (∀ i, exactSource ts i (next i) ∧ retains a l i (next i)) ∧
    (∀ (K : Type) (use : K → I ⊕ OpenFile Party sarbash),
      settlement (a ∘ use) (l ∘ use) (next ∘ use) ∧ certifiedBy (next ∘ use) f) ∧
    six (next ∘ Sum.inl) (hearings atFile xs (next ∘ Sum.inl)) f target C

theorem hearings_exact :
    withHearings fs held atFile xs target C ↔
      reconstructed fs held sarbash ∧ C (totals fs) ∧ fitsTargets (requestList fs atFile xs) target := by
  constructor
  · rintro ⟨ts,next,f,good,ok,all,h⟩
    let src := next ∘ Sum.inl
    have kept (i) : Preserved (ts i).start (src i) := (ok (.inl i)).2.1
    have values : (fun i => amounts (src i).book) = totals fs :=
      funext fun i => totals_exact fs (ts i) (kept i)
    obtain ⟨money,give⟩ := (six_exact ..).mp h
    rw [← requests_exact fs atFile xs ts src kept,← values]
    exact ⟨⟨ts,next,f,good,ok,all⟩,((cash_exact ..).mp money).2,must_fit _ _ (admissibleAt src (hearings atFile xs src)) good give⟩
  rintro ⟨⟨ts,next,f,good,ok,all⟩,money,fit⟩
  let src := next ∘ Sum.inl
  have kept (i) : Preserved (ts i).start (src i) := (ok (.inl i)).2.1
  have values : (fun i => amounts (src i).book) = totals fs :=
    funext fun i => totals_exact fs (ts i) (kept i)
  rw [← requests_exact fs atFile xs ts src kept] at fit
  rw [← values] at money
  obtain ⟨pick,h⟩ := (possible_six src f (hearings atFile xs src) target C good
    (all I Sum.inl).2).mpr ⟨money,fit⟩
  exact ⟨ts,next,changeLaw pick f,changed_sound pick good,ok,
    fun K use => ⟨(all K use).1,reselect _ pick f (all K use).2⟩,h⟩

theorem joint_condition (constraint : (I → Cash → Nat) → (J → Nat) → Prop) :
    (∃ awards, withHearings fs held atFile xs awards (fun money => constraint money awards)) ↔
    reconstructed fs held sarbash ∧
      ∃ awards, constraint (totals fs) awards ∧ fitsTargets (requestList fs atFile xs) awards := by
  simp only [hearings_exact]
  constructor
  · rintro ⟨a,h,c,b⟩
    exact ⟨h,a,c,b⟩
  rintro ⟨h,a,c,b⟩
  exact ⟨a,h,c,b⟩

end OriginTrace
end Obligations.Audit.BookFill.Intake
