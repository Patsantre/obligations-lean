import Audit.BookTraceTargets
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


open Identity
variable {r : Profile} {I : Type}
variable (src : I → Origin.Source Party r)
local notation "DS" => Sales.Timed.revised (books (original src)) (correction src)
local notation "F" => family DS everywhere
local notation "U" => point (I := Copy src) (P := Party) (r := r)
local notation "Plans" => fun i => planOf (expanded DS i)

local notation "B" => expanded DS
variable (choose : Selection) (f : Question → Reply)

variable {J : Type _} (v : J → Version (Copy src) Party)
def requestsAt (j : J) := requestAt ((B) (v j)) (v j).2

theorem admissibleAt (j : J) : SuretyConsistency.filingModel.admissible (requestsAt src v j) :=
  (summary_ok ((B) (v j)).out ((B) (v j)).cut ((B) (v j)).day (v j).2).2

def six (f : Question → Reply) (target : J → Nat) (C : (I → Cash → Nat) → Prop) :=
  ∃ (y : Portfolio.Answers Plans) (x : I → Cash → Nat),
    explainsAll DS f y ∧ readsCash src y x ∧ C x ∧
    (∀ j, (planOf ((B) (v j))).ledger (y (v j)) .surviving = some (target j)) ∧
    ∀ a, (F).admissible a → Witness F a y ∧
      ∀ i : Version (Copy src) Party, ∀ q : Paragraph,
        Sales.Timed.accepted (query (expanded DS i) (a.history i) q)
          (f (query (expanded DS i) (a.history i) q)) ∧
        ((∃ c, (F).gap a ⟨i,⟨(q,()),c⟩⟩) ↔
          Universal.hasGap (query (expanded DS i) (a.history i) q))


variable (target : J → Nat) (C : (I → Cash → Nat) → Prop)

theorem six_exact :
    six src v f target C ↔ satisfiesCash src f C ∧
      ∀ j, f (issue (requestsAt src v j)) = decisionOf (target j) := by
  constructor
  · rintro ⟨y,x,e,read,c,hit,all⟩
    refine ⟨⟨y,x,e,read,c,all⟩,?_⟩
    intro j
    have w := (all U ⟨rfl,rfl⟩).1
    have base : Witness (Portfolio.combined Plans (commonFields DS) (fun u => u = Prod.snd)) U y :=
      ⟨w.1.1.1,w.2⟩
    have actual := ((Portfolio.witness_iff ..).mp base).2 (v j)
    exact (e (v j) (paragraph .suit)).trans
      ((suit_reply _ (v j).2 _ actual).trans (congrArg (fun n => (⟨paragraph .suit,PUnit.unit,n⟩ : Reply)) (hit j)))
  rintro ⟨⟨y,x,e,read,c,all⟩,hit⟩
  refine ⟨y,x,e,read,c,?_,all⟩
  intro j
  have w := (all U ⟨rfl,rfl⟩).1
  have base : Witness (Portfolio.combined Plans (commonFields DS) (fun u => u = Prod.snd)) U y :=
    ⟨w.1.1.1,w.2⟩
  have actual := ((Portfolio.witness_iff ..).mp base).2 (v j)
  have eq := (suit_reply _ (v j).2 _ actual).symm.trans ((e (v j) (paragraph .suit)).symm.trans (hit j))
  unfold decisionOf at eq
  injection eq with _ s
  injection s

theorem possible_six (ok : sound f) (base : certifiedBy src f) :
    (∃ pick, six src v (changeLaw pick f) target C) ↔
      C (fun i => amounts (src i).book) ∧ fitsTargets (requestsAt src v) target := by
  constructor
  · rintro ⟨pick,h⟩
    obtain ⟨cash,give⟩ := (six_exact ..).mp h
    exact ⟨((cash_exact ..).mp cash).2,must_fit _ _ (admissibleAt src v) (changed_sound pick ok) give⟩
  rintro ⟨money,fit⟩
  obtain ⟨pick,hit⟩ := extend_targets _ _ fit
  refine ⟨pick,(six_exact ..).mpr ⟨(cash_exact ..).mpr ⟨reselect src pick f base,money⟩,?_⟩⟩
  intro j
  rw [changed_issue,hit]

end OriginTrace
end Obligations.Audit.BookFill.Intake
